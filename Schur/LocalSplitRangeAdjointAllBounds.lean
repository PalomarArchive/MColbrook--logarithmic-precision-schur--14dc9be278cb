module
public import Schur.LocalSplitRangeLeftRejectBounds
public import Schur.LocalSplitRangeTriangularRejectBounds
public import Schur.LocalSplitRangeAdjointBounds
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM SchurFormal.LocalSplitWorkspace
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

theorem range_adjoint_all_paths_bounded {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (h : SplitThresholdContext s b p used) (hb : 2 ≤ b)
    (hpc : s.pc=5500) (hflag : s.naturals 63=0)
    (X : Matrix (Fin p.m) (Fin p.m) ℂ)
    (hU : factorMemoryMatrix p.m s.memory (rangeU p.work p.m)=(qrHouseholderStates b X p.m).2)
    (hR : factorMemoryMatrix p.m s.memory (rangeR p.work p.m)=qrHouseholderR b X)
    (hsep : p.basis+2*p.m*p.m ≤ p.work) (storage : StorageInvariant s)
    (M : ℕ) (res : SplitNaturalResources p M) (hNat : ∀r,s.naturals r ≤ M) :
    ∃steps ≤ 41*p.m*p.m+40,
      SplitLateReturn s (runFrom splitProgram A tape s steps) b p used ∧
      (∀r,(runFrom splitProgram A tape s steps).naturals r ≤ M) ∧
      (∀u,u ≤ steps → ∀r,(runFrom splitProgram A tape s u).naturals r ≤ M^(2^64)) := by
  by_cases safeQ : matrixMagnitudeSafe p.R (qrHouseholderQ b X)
  · by_cases safeR : matrixMagnitudeSafe p.R (qrHouseholderR b X)
    · obtain ⟨steps,hsteps,frame,pc,_,_,st,endNat,prefixNat,mem⟩:=range_adjoint_stage_bounded A tape s b p used h hb hpc hflag
        X hU hR safeQ safeR hsep storage M res hNat
      exact ⟨steps,hsteps,split_late_success_return s _ b p used h frame pc st (fun a ha _=>mem a ha),endNat,prefixNat⟩
    · obtain ⟨cu,hcu,cr,hcr,result,endNat,prefixNat⟩:=range_triangular_reject_bounded A tape s b p used h storage hpc hflag
        X hU hR safeQ safeR M res hNat
      exact ⟨6+(cu+(6+(cr+3))),by nlinarith only [hcu,hcr],result,endNat,prefixNat⟩
  · obtain ⟨cs,hcs,result,endNat,prefixNat⟩:=range_left_reject_bounded A tape s b p used h storage hpc hflag X hU safeQ M res hNat
    exact ⟨6+(cs+3),by nlinarith only [hcs],result,endNat,prefixNat⟩

end SchurFormal.LocalSplitVM
