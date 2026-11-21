module
public import Schur.LocalSplitRangeFactor
public import Schur.LocalSplitRangeAdjoint
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
open SchurFormal.LocalSplitWorkspace
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem range_suffix_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (h : SplitThresholdContext s b p used) (hb : 2≤b) (hm : 1≤p.m)
    (hsmall : (p.m:ℝ)*roundingUnit b≤1/128)
    (hpc : s.pc=3782) (hflag : s.naturals 9=0)
    (P O : Matrix (Fin p.m) (Fin p.m) ℂ)
    (hP : factorMemoryMatrix p.m s.memory p.work=P)
    (hO : factorMemoryMatrix p.m s.memory (rangeO p.work p.m)=O)
    (hSafe : matrixMagnitudeSafe p.R (roundedMatrixMul b P O))
    (hSafeQ : matrixMagnitudeSafe p.R (qrHouseholderQ b (roundedMatrixMul b P O)))
    (hSafeR : matrixMagnitudeSafe p.R (qrHouseholderR b (roundedMatrixMul b P O)))
    (hsep : p.basis+2*p.m*p.m≤p.work) (storage : StorageInvariant s) :
    ∃steps≤16384*(p.m+1)^3,
      let t:=runFrom splitProgram A tape s steps
      SplitCallFrame s t ∧ t.pc=5999 ∧ SplitThresholdContext t b p used ∧
      factorMemoryMatrix p.m t.memory p.basis=qrHouseholderQ b (roundedMatrixMul b P O) ∧
      StorageInvariant t ∧
      ∀a,(a<p.basis ∨ p.basis+2*p.m*p.m≤a)→
        (a<p.work ∨ envelope p.work p.m≤a)→t.memory a=s.memory a := by
  obtain ⟨cf,hcf,ff,fpc,flag,ctx,store,fR,fU,fout⟩:=range_factor_stage_return A tape s b p used h hb hm
    hsmall hpc hflag P O hP hO hSafe storage
  let f:=runFrom splitProgram A tape s cf
  obtain ⟨ca,hca,fa,apc,actx,aval,astore,aout⟩:=range_adjoint_stage_return A tape f b p used ctx hb fpc flag
    (roundedMatrixMul b P O) fU fR hSafeQ hSafeR hsep store
  let t:=runFrom splitProgram A tape f ca
  have execution : runFrom splitProgram A tape s (cf+ca)=t:=Operational.runFrom_add A tape s cf ca
  refine ⟨cf+ca,by nlinarith,?_⟩
  rw [execution]
  exact ⟨split_frame_trans s f t ff fa,apc,actx,aval,astore,
    fun a ha hw=>(aout a ha).trans (fout a hw)⟩

#print axioms range_suffix_return
end SchurFormal.LocalSplitVM
