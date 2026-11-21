module
public import Schur.BFSActualPrograms
public import Schur.BFSLevelNumericalCall
public import Schur.LocalSplitKernel
public import Schur.QRStorageFrame
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue LocalSplitVM QRFactorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 30000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- The concrete numerical child, rather than a numerical oracle, supplies its
rank, identity branch, computed basis and exact random counters to the sweep. -/
theorem actual_numerical_some {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (C : Matrix (Fin p.m) (Fin p.m) ℂ) (out : LocalSplitResult p.m)
    (hb : 2 ≤ b) (hm : 1 ≤ p.m) (hsmall : (p.m:ℝ)*roundingUnit b ≤ 1/128)
    (hdecode : 2*p.m+1<2^b) (hell : 1 ≤ p.ell) (hem : p.ell ≤ p.width)
    (hwb : p.width ≤ b) (hJ : 1 ≤ p.terms)
    (hscaled : roundingUnit b*((p.terms:ℝ)+1)^2 ≤ 1/(2:ℝ)^60)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 1200 (by decide))
    (h : SplitInputs (projectState (numericalEmbedding actualLocalSplitKernel).toRegisterEmbedding 0 s)
      b p used) (storage : StorageInvariant s)
    (hC : factorMemoryMatrix p.m s.memory p.input=C)
    (hsep : p.input+2*p.m*p.m ≤ p.work) (hBasis : p.basis+2*p.m*p.m ≤ p.work)
    (hused : used ≤ p.cap)
    (hcap : ∀ r, r ≤ p.m → used+p.m*r ≤ p.cap → s.usedBits+2*p.width*(p.m*r) ≤ cap)
    (hvalue : localSplitValue tape b p.count p.terms p.ell p.width p.cap p.R p.horizontal
      p.cut C s.usedBits used=some out) :
    ∃ steps, steps ≤ (p.count+2)*32768*(p.m+1)^3+
        1024*(p.m+1)^2*(p.width+p.terms+1)+1 ∧
      let t := runFrom actualLevelProgram A tape s steps
      t.pc=controlLabel actualLocalSplitKernel 74 (by decide) ∧ t.status=.running ∧
      t.precision=some b ∧ t.usedBits=out.nextBit ∧ t.naturals 196=out.rank.val ∧
      t.naturals 197=(if out.rank.val=0 ∨ out.rank.val=p.m then 1 else 0) ∧
      t.naturals 198=0 ∧ t.naturals 199=out.nextEntry ∧
      (if out.rank.val=0 ∨ out.rank.val=p.m then out.basis=1
        else factorMemoryMatrix p.m t.memory p.basis=out.basis) ∧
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
  obtain ⟨T,hT,hPC,hStatus,hPrecision,hBits,hRank,hIdentity,hFlag,hUsed,hBasisValue,hStored,hOutside⟩ :=
    split_entry_some A tape u b p used C out hb hm hsmall hdecode hell hem hwb hJ hscaled
      rfl h hStorage hC hsep hBasis hused hcap hvalue
  obtain ⟨fpc,fs,fm,fp,fb,fn,_,frameN,frameR,counters⟩ :=
    level_numerical_call k A tape s T hpc hPC hStatus
  let t := runFrom actualLevelProgram A tape s (T+1)
  have execution : t=runFrom (levelProgram k) A tape s (T+1) := rfl
  change (runFrom actualLevelProgram A tape s (T+1)).memory=
    (runFrom splitProgram A tape u T).memory at fm
  have hN (i : Fin (splitProgram.extraNaturals+3)) :
      t.naturals (e.naturals i)=(runFrom splitProgram A tape u T).naturals i := fn i
  refine ⟨T+1,by omega,fpc,fs,fp.trans hPrecision,fb.trans hBits,?_,?_,?_,?_,?_,?_,
    frameN,frameR,counters,?_⟩
  · exact (hN 132).trans hRank
  · exact (hN 133).trans hIdentity
  · exact (hN 134).trans hFlag
  · exact (hN 135).trans hUsed
  · rw [fm]
    exact hBasisValue
  · exact runFrom_storageInvariant actualLevelProgram A tape s storage (T+1)
  · intro a ha hw
    rw [fm]
    exact hOutside a ha hw

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
