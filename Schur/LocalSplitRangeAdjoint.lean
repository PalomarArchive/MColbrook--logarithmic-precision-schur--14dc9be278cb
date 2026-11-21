module
public import Schur.LocalSplitLateControl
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

theorem range_adjoint_stage_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (h : SplitThresholdContext s b p used) (hb : 2≤b)
    (hpc : s.pc=5500) (hflag : s.naturals 63=0)
    (X : Matrix (Fin p.m) (Fin p.m) ℂ)
    (hU : factorMemoryMatrix p.m s.memory (rangeU p.work p.m)=(qrHouseholderStates b X p.m).2)
    (hR : factorMemoryMatrix p.m s.memory (rangeR p.work p.m)=qrHouseholderR b X)
    (hSafeQ : matrixMagnitudeSafe p.R (qrHouseholderQ b X))
    (hSafeR : matrixMagnitudeSafe p.R (qrHouseholderR b X))
    (hsep : p.basis+2*p.m*p.m≤p.work) (storage : StorageInvariant s) :
    ∃steps≤41*p.m*p.m+40,
      let t:=runFrom splitProgram A tape s steps
      SplitCallFrame s t ∧ t.pc=5999 ∧ SplitThresholdContext t b p used ∧
      factorMemoryMatrix p.m t.memory p.basis=qrHouseholderQ b X ∧ StorageInvariant t ∧
      ∀a,(a<p.basis ∨ p.basis+2*p.m*p.m≤a)→t.memory a=s.memory a := by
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
  have rzero : r.naturals 9=0:=by simpa only [if_pos hSafeR] using rflag
  let a:=runFrom splitProgram A tape r 5
  obtain ⟨ca,apc,amem,abits,a3,a4,a5⟩:=split_triangular_scan_to_adjoint A tape r b p used rpc ctr rzero
  have fa:=split_late_control_frame A tape r .triangular rpc ctr.status ctr.zero rzero
  have aU : factorMemoryMatrix p.m a.memory (rangeU p.work p.m)=(qrHouseholderStates b X p.m).2:=by
    rw [amem,rmem,wmem,umem,vmem];exact hU
  have sta : StorageInvariant a:=runFrom_storageInvariant _ A tape r
    (runFrom_storageInvariant _ A tape w (runFrom_storageInvariant _ A tape u
      (runFrom_storageInvariant _ A tape v (runFrom_storageInvariant _ A tape s storage _) _) _) _) _
  let ct:=17*(p.m*p.m)+6
  let t:=runFrom splitProgram A tape a ct
  obtain ⟨ft,tpc,tvalue,tout⟩:=split_adjoint_call A tape a b p ((qrHouseholderStates b X p.m).2)
    hb apc ca.status ca.precision a3 a4 a5 hsep aU sta
  have finish:=split_adjoint_finish A tape t tpc ft.status
  let z:=({t with pc:=5999}:MachineState splitProgram)
  have fz : SplitCallFrame t z:=⟨ft.status,rfl,rfl,fun _ _=>rfl,fun _ _=>rfl⟩
  have frame:=split_frame_trans s v z fv (split_frame_trans v u z fu (split_frame_trans u w z fw
    (split_frame_trans w r z fr (split_frame_trans r a z fa (split_frame_trans a t z ft fz)))))
  have execution : runFrom splitProgram A tape s (6+(cu+(6+(cr+(5+(ct+1))))))=z:=by
    rw [Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,finish]
  refine ⟨6+(cu+(6+(cr+(5+(ct+1))))),by dsimp [ct];nlinarith,?_⟩
  rw [execution]
  refine ⟨frame,rfl,split_threshold_context_call s z b p used h frame,tvalue,?_,?_⟩
  · have st:=runFrom_storageInvariant splitProgram A tape s storage (6+(cu+(6+(cr+(5+(ct+1))))))
    rwa [execution] at st
  · intro addr ha
    exact (tout addr ha).trans ((congrFun amem addr).trans ((congrFun rmem addr).trans
      ((congrFun wmem addr).trans ((congrFun umem addr).trans (congrFun vmem addr)))))

#print axioms range_adjoint_stage_return
end SchurFormal.LocalSplitVM
