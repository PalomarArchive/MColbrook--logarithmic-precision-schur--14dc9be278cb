module
public import Schur.BFSActualPrograms
public import Schur.BFSLevelNumericalCall
public import Schur.LocalSplitAllPathsKernel
public import Schur.QRStorageFrame
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue LocalSplitVM QRFactorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- The concrete numerical child returns on every tape, including all its
prescribed exceptional branches. No successful value execution is assumed. -/
theorem actual_numerical_all_paths {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (hb : 2 ≤ b) (hm : 1 ≤ p.m) (hsmall : (p.m:ℝ)*roundingUnit b ≤ 1/128)
    (hdecode : 2*p.m+1<2^b) (hell : 1 ≤ p.ell) (hem : p.ell ≤ p.width)
    (hwb : p.width ≤ b) (hJ : 1 ≤ p.terms)
    (hscaled : roundingUnit b*((p.terms:ℝ)+1)^2 ≤ 1/(2:ℝ)^60)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 1200 (by decide))
    (h : SplitInputs (projectState (numericalEmbedding actualLocalSplitKernel).toRegisterEmbedding 0 s)
      b p used) (storage : StorageInvariant s)
    (hsep : p.input+2*p.m*p.m ≤ p.work) (hBasis : p.basis+2*p.m*p.m ≤ p.work)
    (hused : used ≤ p.cap)
    (hcap : ∀ r, r ≤ p.m → used+p.m*r ≤ p.cap → s.usedBits+2*p.width*(p.m*r) ≤ cap) :
    ∃ steps, steps ≤ (p.count+2)*32768*(p.m+1)^3+
        1024*(p.m+1)^2*(p.width+p.terms+1)+1 ∧
      let t := runFrom actualLevelProgram A tape s steps
      t.pc=controlLabel actualLocalSplitKernel 74 (by decide) ∧ t.status=.running ∧
      t.precision=some b ∧ t.usedBits ≤ s.usedBits+2*p.width*(p.m*p.m) ∧
      (t.naturals 198=0 ∨ t.naturals 198=1) ∧
      (t.naturals 197=0 ∨ t.naturals 197=1) ∧
      (t.naturals 198=0 → t.naturals 196 ≤ p.m) ∧
      (used ≤ t.naturals 199 ∧ t.naturals 199 ≤ p.cap) ∧
      StorageInvariant t ∧
      (∀ r : Fin (actualLevelProgram.extraNaturals+3), r.val<64 → t.naturals r=s.naturals r) ∧
      (∀ r : Fin actualLevelProgram.realRegisters, r.val<32 → t.reals r=s.reals r) ∧
      CounterFrame actualLocalSplitKernel s t ∧
      ∀ a, (a<p.basis ∨ p.basis+2*p.m*p.m ≤ a) →
        (a<p.work ∨ LocalSplitWorkspace.envelope p.work p.m ≤ a) → t.memory a=s.memory a := by
  let k := actualLocalSplitKernel
  let e := numericalEmbedding k
  let u := projectState e.toRegisterEmbedding 0 s
  have hStorage := projectState_storageInvariant e.toRegisterEmbedding 0 s storage
  obtain ⟨T,hT,result⟩ := split_entry_all_paths A tape u b p used hb hm hsmall hdecode
    hell hem hwb hJ hscaled rfl h hStorage hsep hBasis hused hcap
  obtain ⟨fpc,fs,fm,fp,fb,fn,_,frameN,frameR,counters⟩ :=
    level_numerical_call k A tape s T hpc result.pc result.status
  let t := runFrom actualLevelProgram A tape s (T+1)
  change t.memory=(runFrom splitProgram A tape u T).memory at fm
  have hN (i : Fin (splitProgram.extraNaturals+3)) :
      t.naturals (e.naturals i)=(runFrom splitProgram A tape u T).naturals i := fn i
  refine ⟨T+1,by omega,fpc,fs,fp.trans result.precision,?_,?_,?_,?_,?_,?_,
    frameN,frameR,counters,?_⟩
  · exact fb.trans_le result.bits
  · rcases result.flag with hzero | hone
    · exact Or.inl ((hN 134).trans hzero)
    · exact Or.inr ((hN 134).trans hone)
  · rcases result.identity with hzero | hone
    · exact Or.inl ((hN 133).trans hzero)
    · exact Or.inr ((hN 133).trans hone)
  · intro hflag
    have sourceFlag : (runFrom splitProgram A tape u T).naturals 134=0 :=
      (hN 134).symm.trans hflag
    exact (hN 132).trans_le (result.rank sourceFlag)
  · exact ⟨result.entries.1.trans_eq (hN 135).symm,(hN 135).trans_le result.entries.2⟩
  · exact runFrom_storageInvariant actualLevelProgram A tape s storage (T+1)
  · intro a ha hw
    rw [fm]
    exact result.memory a ha hw

#print axioms actual_numerical_all_paths
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
