module
public import Schur.BFSLevelIdentityValue
public import Schur.LocalSplitValue
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue MultiplyVM
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- Successful numerical decoding materialises the source basis in both the
identity and nontrivial branches before the global frame copy. -/
theorem numerical_basis_ready {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : FairBitTape cap) (s : MachineState (levelProgram k))
    (out : LocalSplitResult (s.naturals 5))
    (hpc : s.pc=controlLabel k 74 (by decide)) (hs : s.status=.running)
    (hrank : s.naturals 196=out.rank.val)
    (hidentity : s.naturals 197=(if out.rank.val=0 ∨ out.rank.val=s.naturals 5 then 1 else 0))
    (hflag : s.naturals 198=0) (hentry : s.naturals 199=out.nextEntry)
    (hbasis : if out.rank.val=0 ∨ out.rank.val=s.naturals 5 then out.basis=1
      else memoryMatrix (s.naturals 5) (s.naturals 15) s.memory=out.basis)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (hzero : realValue (s.reals 8)=0) (hone : realValue (s.reals 9)=1) :
    ∃ T, T ≤ 8*s.naturals 5*s.naturals 5+5*s.naturals 5+22 ∧
      let f := runFrom (levelProgram k) A tape s T
      f.pc=controlLabel k 90 (by decide) ∧ f.status=.running ∧
      memoryMatrix (s.naturals 5) (s.naturals 15) f.memory=out.basis ∧
      f.precision=s.precision ∧ f.usedBits=s.usedBits ∧ f.reals=s.reals ∧
      f.naturals 6=out.rank.val ∧ f.naturals 7=out.nextEntry ∧
      (∀ r : Fin ((levelProgram k).extraNaturals+3), (r.val<32 ∨ 41 ≤ r.val) →
        r≠6 → r≠7 → f.naturals r=s.naturals r) ∧ CounterFrame k s f ∧
      ∀ a, a<s.naturals 15 ∨ s.naturals 15+2*s.naturals 5*s.naturals 5 ≤ a →
        f.memory a=s.memory a := by
  have hr : s.naturals 196 ≤ s.naturals 5 := by have hi:=out.rank.isLt;omega
  have hDecode := numerical_decode_steps k A tape s hpc hs hz hflag hr
  let d := numericalDecodeAfter k s
  have hdNat (r : Fin ((levelProgram k).extraNaturals+3)) (h6 : r≠6) (h7 : r≠7) :
      d.naturals r=s.naturals r := by
    simp [d,numericalDecodeAfter,Function.update_apply,h6,h7]
  have hdZero : d.naturals 30=0 := by
    simpa [d,numericalDecodeAfter,Function.update_apply,Fin.ext_iff] using hz
  have hdOne : d.naturals 31=1 := by
    simpa [d,numericalDecodeAfter,Function.update_apply,Fin.ext_iff] using h1
  have hdTwo : d.naturals 29=2 := by
    simpa [d,numericalDecodeAfter,Function.update_apply,Fin.ext_iff] using h2
  have hdM : d.naturals 5=s.naturals 5 := by simp [d,numericalDecodeAfter,Fin.ext_iff]
  have hdBasis : d.naturals 15=s.naturals 15 := by simp [d,numericalDecodeAfter,Fin.ext_iff]
  have hdSix : d.naturals 6=out.rank.val := by simpa [d,numericalDecodeAfter,Fin.ext_iff] using hrank
  have hdSeven : d.naturals 7=out.nextEntry := by simpa [d,numericalDecodeAfter,Fin.ext_iff] using hentry
  by_cases trivial : out.rank.val=0 ∨ out.rank.val=s.naturals 5
  · have hdPC : d.pc=controlLabel k 79 (by decide) := by
      change (if s.naturals 197=0 then controlLabel k 90 (by decide) else controlLabel k 79 (by decide))=_
      rw [hidentity,if_pos trivial]
      rfl
    have hBasisIdentity : out.basis=1 := by simpa only [if_pos trivial] using hbasis
    obtain ⟨fpc,fs,fvalue,fp,fb,fr,fn,counters,outside⟩ :=
      identity_materialisation_value k A tape d hdPC hs hdZero hdOne hdTwo hzero hone
    let t := 8*s.naturals 5*s.naturals 5+5*s.naturals 5+17
    have hRun : runFrom (levelProgram k) A tape s (5+t)=
        runFrom (levelProgram k) A tape d t := by
      rw [Operational.runFrom_add,hDecode]
    refine ⟨5+t,by dsimp [t];omega,?_⟩
    rw [hRun]
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · simpa [t,d,numericalDecodeAfter,Function.update_apply,Fin.ext_iff] using fpc
    · simpa only [hdM] using fs
    · rw [hdM,hdBasis] at fvalue
      simpa only [t,hBasisIdentity] using fvalue
    · simpa [t,d,numericalDecodeAfter,Function.update_apply,Fin.ext_iff] using fp
    · simpa [t,d,numericalDecodeAfter,Function.update_apply,Fin.ext_iff] using fb
    · simpa [t,d,numericalDecodeAfter,Function.update_apply,Fin.ext_iff] using fr
    · have h := fn 6 (Or.inl (by change 6<32;decide))
      simpa only [hdM,hdSix] using h
    · have h := fn 7 (Or.inl (by change 7<32;decide))
      simpa only [hdM,hdSeven] using h
    · intro r hr h6 h7
      have h := fn r hr
      simpa only [hdM,hdNat r h6 h7] using h
    · apply CounterFrame_trans k s d _ (numericalDecode_counter_frame k s)
      simpa only [hdM] using counters
    · intro a ha
      simpa [t,d,numericalDecodeAfter,Function.update_apply,Fin.ext_iff] using
        outside a (by simpa only [hdM,hdBasis] using ha)
  · have hdPC : d.pc=controlLabel k 90 (by decide) := by
      change (if s.naturals 197=0 then controlLabel k 90 (by decide) else controlLabel k 79 (by decide))=_
      rw [hidentity,if_neg trivial]
      rfl
    refine ⟨5,by omega,?_⟩
    rw [hDecode]
    refine ⟨hdPC,hs,?_,rfl,rfl,rfl,hdSix,hdSeven,?_,numericalDecode_counter_frame k s,?_⟩
    · change memoryMatrix (s.naturals 5) (s.naturals 15) s.memory=out.basis
      simpa only [if_neg trivial] using hbasis
    · intro r hr h6 h7
      exact hdNat r h6 h7
    · intro a ha
      rfl

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
