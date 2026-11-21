module
public import Schur.LocalSplitAllPathsFrame
public import Schur.LocalSplitLateControlBounds
public import Schur.LocalSplitScanBoundedCall
public import Schur.LoopPrefixTools
public import Schur.LocalSplitRangeAdjoint
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM SchurFormal.LocalSplitWorkspace
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

theorem range_left_reject_bounded {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (h : SplitThresholdContext s b p used) (storage : StorageInvariant s)
    (hpc : s.pc=5500) (hflag : s.naturals 63=0)
    (X : Matrix (Fin p.m) (Fin p.m) ℂ)
    (hU : factorMemoryMatrix p.m s.memory (rangeU p.work p.m)=(qrHouseholderStates b X p.m).2)
    (hUnsafe : ¬matrixMagnitudeSafe p.R (qrHouseholderQ b X))
    (M : ℕ) (res : SplitNaturalResources p M) (hNat : ∀r,s.naturals r ≤ M) :
    ∃cs≤12*p.m*p.m+5,
      SplitLateReturn s (runFrom splitProgram A tape s (6+(cs+3))) b p used ∧
      (∀r,(runFrom splitProgram A tape s (6+(cs+3))).naturals r ≤ M) ∧
      (∀u,u ≤ 6+(cs+3) → ∀r,(runFrom splitProgram A tape s u).naturals r ≤ M^(2^64)) := by
  let v:=runFrom splitProgram A tape s 6
  obtain ⟨cv,vpc,vmem,_,v3,v4,vlo,vhi⟩:=split_factor_to_scan_left A tape s b p used hpc h hflag
  have fv:=split_late_control_frame A tape s .factor hpc h.status h.zero hflag
  have bv:=split_late_control_natural_bounds A tape s .factor M hpc h.status h.zero hflag res.literals hNat
  have heap:=res.heap
  dsimp [envelope] at heap
  have roomU : rangeU p.work p.m+2*p.m*p.m+1 ≤ M:=by dsimp [rangeU];nlinarith only [heap]
  have vU : factorMemoryMatrix p.m v.memory (rangeU p.work p.m)=(qrHouseholderStates b X p.m).2:=by
    rw [vmem]
    exact hU
  obtain ⟨cs,hcs,fg,gpc,gflag,gmem,gNat,gPrefix⟩:=split_scan_bounded_call A tape v .left (rangeU p.work p.m) p.R
    ((qrHouseholderStates b X p.m).2) vpc cv.status v3 v4 vlo vhi vU M bv.1 roomU
  let g:=runFrom splitProgram A tape v cs
  have cg:=split_threshold_context_call v g b p used cv fg
  have unsafeLeft : ¬matrixMagnitudeSafe p.R ((qrHouseholderStates b X p.m).2):=by
    intro safe
    exact hUnsafe ((CheckedNewtonVM.leftTransform_magnitude_iff b p.R X).mp safe)
  have currentFlag : g.naturals 9=(if matrixMagnitudeSafe p.R ((qrHouseholderStates b X p.m).2) then 0 else 1):=gflag
  have failed : g.naturals 9≠0:=by rw [currentFlag,if_neg unsafeLeft];norm_num
  have gs : StorageInvariant g:=runFrom_storageInvariant _ A tape v (runFrom_storageInvariant _ A tape s storage 6) cs
  have result:=split_rejected_late_return A tape g .left b p used cg gs gpc failed
  have frame:=split_frame_trans s v g fv fg
  have finish:=split_guard_rejected_steps A tape g .left gpc cg.status cg.zero failed
  have br:=split_reject_natural_bounds A tape g .left M gpc cg.status cg.zero failed res.literals gNat
  have scanLift : ∀u,u ≤ cs → ∀r,(runFrom splitProgram A tape v u).naturals r ≤ M^(2^64):=
    fun u hu r=>(gPrefix u hu r).trans (Nat.le_self_pow (by decide) M)
  have body:=prefix_naturals_append A tape v g cs 3 (M^(2^64)) rfl scanLift br.2
  have full:=prefix_naturals_append A tape s v 6 (cs+3) (M^(2^64)) rfl bv.2 body
  refine ⟨cs,hcs,?_⟩
  rw [Operational.runFrom_add,Operational.runFrom_add,finish]
  refine ⟨SplitLateReturn.prepend s g _ b p used frame result
    (fun a _ _=>(congrFun gmem a).trans (congrFun vmem a)),?_,full⟩
  intro j
  rw [←finish]
  exact br.1 j


end SchurFormal.LocalSplitVM
