module
public import Schur.LocalSplitAllPathsFrame
public import Schur.LocalSplitLateFrame
public import Schur.LocalSplitScanCall
public import Schur.LocalSplitAdjointCall
public import Schur.CheckedNewtonSource
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.MultiplyVM SchurFormal.QRFactorVM
open SchurFormal.LocalSplitWorkspace
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem range_triangular_reject_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (h : SplitThresholdContext s b p used) (storage : StorageInvariant s)
    (hpc : s.pc=5500) (hflag : s.naturals 63=0)
    (X : Matrix (Fin p.m) (Fin p.m) ℂ)
    (hU : factorMemoryMatrix p.m s.memory (rangeU p.work p.m)=(qrHouseholderStates b X p.m).2)
    (hR : factorMemoryMatrix p.m s.memory (rangeR p.work p.m)=qrHouseholderR b X)
    (hSafeQ : matrixMagnitudeSafe p.R (qrHouseholderQ b X))
    (hUnsafe : ¬matrixMagnitudeSafe p.R (qrHouseholderR b X)) :
    ∃cu≤12*p.m*p.m+5,∃cr≤12*p.m*p.m+5,
      SplitLateReturn s (runFrom splitProgram A tape s (6+(cu+(6+(cr+3))))) b p used := by
  let v:=runFrom splitProgram A tape s 6
  obtain ⟨cv,vpc,vmem,vbits,v3,v4,vlo,vhi⟩:=split_factor_to_scan_left A tape s b p used hpc h hflag
  have fv:=split_late_control_frame A tape s .factor hpc h.status h.zero hflag
  have vU : factorMemoryMatrix p.m v.memory (rangeU p.work p.m)=(qrHouseholderStates b X p.m).2:=by rw [vmem];exact hU
  obtain ⟨cu,hcu,fu,upc,uflag,umem⟩:=split_scan_call A tape v .left (rangeU p.work p.m) p.R
    ((qrHouseholderStates b X p.m).2) vpc cv.status v3 v4 vlo vhi vU
  let u:=runFrom splitProgram A tape v cu
  have ctu:=split_threshold_context_call v u b p used cv fu
  have uzero : u.naturals 9=0:=by
    simpa only [if_pos ((CheckedNewtonVM.leftTransform_magnitude_iff b p.R X).mpr hSafeQ)] using uflag
  let w:=runFrom splitProgram A tape u 6
  obtain ⟨cw,wpc,wmem,wbits,w3,w4,wlo,whi⟩:=split_left_scan_to_triangular A tape u b p used upc ctu uzero
  have fw:=split_late_control_frame A tape u .left upc ctu.status ctu.zero uzero
  have wR : factorMemoryMatrix p.m w.memory (rangeR p.work p.m)=qrHouseholderR b X:=by rw [wmem,umem,vmem];exact hR
  obtain ⟨cr,hcr,fr,rpc,rflag,rmem⟩:=split_scan_call A tape w .triangular (rangeR p.work p.m) p.R
    (qrHouseholderR b X) wpc cw.status w3 w4 wlo whi wR
  let r:=runFrom splitProgram A tape w cr
  have ctr:=split_threshold_context_call w r b p used cw fr
  have currentFlag : r.naturals 9=(if matrixMagnitudeSafe p.R (qrHouseholderR b X) then 0 else 1):=rflag
  have failed : r.naturals 9≠0:=by rw [currentFlag,if_neg hUnsafe];norm_num
  have sr : StorageInvariant r:=runFrom_storageInvariant _ A tape w
    (runFrom_storageInvariant _ A tape u
      (runFrom_storageInvariant _ A tape v (runFrom_storageInvariant _ A tape s storage 6) cu) 6) cr
  have result:=split_rejected_late_return A tape r .triangular b p used ctr sr rpc failed
  have frame:=split_frame_trans s v r fv (split_frame_trans v u r fu (split_frame_trans u w r fw fr))
  have finish:=split_guard_rejected_steps A tape r .triangular rpc ctr.status ctr.zero failed
  refine ⟨cu,hcu,cr,hcr,?_⟩
  rw [Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,finish]
  exact SplitLateReturn.prepend s r _ b p used frame result
    (fun a _ _=>(congrFun rmem a).trans ((congrFun wmem a).trans
      ((congrFun umem a).trans (congrFun vmem a))))

end SchurFormal.LocalSplitVM
