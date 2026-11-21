module
public import Schur.LocalSplitLateControlBounds
public import Schur.LocalSplitScanBoundedCall
public import Schur.LocalSplitMatrixCallBounds
public import Schur.LoopPrefixTools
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

theorem range_adjoint_stage_bounded {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used : ℕ)
    (h : SplitThresholdContext s b p used) (hb : 2≤b)
    (hpc : s.pc=5500) (hflag : s.naturals 63=0)
    (X : Matrix (Fin p.m) (Fin p.m) ℂ)
    (hU : factorMemoryMatrix p.m s.memory (rangeU p.work p.m)=(qrHouseholderStates b X p.m).2)
    (hR : factorMemoryMatrix p.m s.memory (rangeR p.work p.m)=qrHouseholderR b X)
    (hSafeQ : matrixMagnitudeSafe p.R (qrHouseholderQ b X))
    (hSafeR : matrixMagnitudeSafe p.R (qrHouseholderR b X))
    (hsep : p.basis+2*p.m*p.m≤p.work) (storage : StorageInvariant s)
    (M : ℕ) (res : SplitNaturalResources p M) (hNat : ∀r,s.naturals r ≤ M) :
    ∃steps≤41*p.m*p.m+40,
      let t:=runFrom splitProgram A tape s steps
      SplitCallFrame s t ∧ t.pc=5999 ∧ SplitThresholdContext t b p used ∧
      factorMemoryMatrix p.m t.memory p.basis=qrHouseholderQ b X ∧ StorageInvariant t ∧
      (∀r,t.naturals r ≤ M) ∧
      (∀u,u ≤ steps → ∀r,(runFrom splitProgram A tape s u).naturals r ≤ M^(2^64)) ∧
      ∀a,(a<p.basis ∨ p.basis+2*p.m*p.m≤a)→t.memory a=s.memory a := by
  let v:=runFrom splitProgram A tape s 6
  obtain ⟨cv,vpc,vmem,vbits,v3,v4,vlo,vhi⟩:=split_factor_to_scan_left A tape s b p used hpc h hflag
  have fv:=split_late_control_frame A tape s .factor hpc h.status h.zero hflag
  have bv:=split_late_control_natural_bounds A tape s .factor M hpc h.status h.zero hflag res.literals hNat
  have heap:=res.heap
  dsimp [envelope] at heap
  have roomU : rangeU p.work p.m+2*p.m*p.m+1 ≤ M:=by dsimp [rangeU];nlinarith only [heap]
  have roomR : rangeR p.work p.m+2*p.m*p.m+1 ≤ M:=by dsimp [rangeR];nlinarith only [heap]
  have vU : factorMemoryMatrix p.m v.memory (rangeU p.work p.m)=(qrHouseholderStates b X p.m).2:=by rw [vmem];exact hU
  obtain ⟨cu,hcu,fu,upc,uflag,umem,uNat,uPrefix⟩:=split_scan_bounded_call A tape v .left (rangeU p.work p.m) p.R
    ((qrHouseholderStates b X p.m).2) vpc cv.status v3 v4 vlo vhi vU M bv.1 roomU
  let u:=runFrom splitProgram A tape v cu
  have ctu:=split_threshold_context_call v u b p used cv fu
  have uzero : u.naturals 9=0:=by
    simpa only [if_pos ((CheckedNewtonVM.leftTransform_magnitude_iff b p.R X).mpr hSafeQ)] using uflag
  let w:=runFrom splitProgram A tape u 6
  obtain ⟨cw,wpc,wmem,wbits,w3,w4,wlo,whi⟩:=split_left_scan_to_triangular A tape u b p used upc ctu uzero
  have fw:=split_late_control_frame A tape u .left upc ctu.status ctu.zero uzero
  have bw:=split_late_control_natural_bounds A tape u .left M upc ctu.status ctu.zero uzero res.literals uNat
  have wR : factorMemoryMatrix p.m w.memory (rangeR p.work p.m)=qrHouseholderR b X:=by rw [wmem,umem,vmem];exact hR
  obtain ⟨cr,hcr,fr,rpc,rflag,rmem,rNat,rPrefix⟩:=split_scan_bounded_call A tape w .triangular (rangeR p.work p.m) p.R
    (qrHouseholderR b X) wpc cw.status w3 w4 wlo whi wR M bw.1 roomR
  let r:=runFrom splitProgram A tape w cr
  have ctr:=split_threshold_context_call w r b p used cw fr
  have rzero : r.naturals 9=0:=by simpa only [if_pos hSafeR] using rflag
  let a:=runFrom splitProgram A tape r 5
  obtain ⟨ca,apc,amem,abits,a3,a4,a5⟩:=split_triangular_scan_to_adjoint A tape r b p used rpc ctr rzero
  have fa:=split_late_control_frame A tape r .triangular rpc ctr.status ctr.zero rzero
  have ba:=split_late_control_natural_bounds A tape r .triangular M rpc ctr.status ctr.zero rzero res.literals rNat
  have aU : factorMemoryMatrix p.m a.memory (rangeU p.work p.m)=(qrHouseholderStates b X p.m).2:=by
    rw [amem,rmem,wmem,umem,vmem];exact hU
  have sta : StorageInvariant a:=runFrom_storageInvariant _ A tape r
    (runFrom_storageInvariant _ A tape w (runFrom_storageInvariant _ A tape u
      (runFrom_storageInvariant _ A tape v (runFrom_storageInvariant _ A tape s storage _) _) _) _) _
  let ct:=17*(p.m*p.m)+6
  let t:=runFrom splitProgram A tape a ct
  obtain ⟨ft,tpc,tvalue,tout⟩:=split_adjoint_call A tape a b p ((qrHouseholderStates b X p.m).2)
    hb apc ca.status ca.precision a3 a4 a5 hsep aU sta
  have bt:=split_adjoint_natural_bounds A tape a b p M apc ca.status ca.precision a3 a4 a5 hsep res ba.1
  have finish:=split_adjoint_finish A tape t tpc ft.status
  let z:=({t with pc:=5999}:MachineState splitProgram)
  have fz : SplitCallFrame t z:=⟨ft.status,rfl,rfl,fun _ _=>rfl,fun _ _=>rfl⟩
  have frame:=split_frame_trans s v z fv (split_frame_trans v u z fu (split_frame_trans u w z fw
    (split_frame_trans w r z fr (split_frame_trans r a z fa (split_frame_trans a t z ft fz)))))
  have lastBound:=split_fixed_prefix A tape t M 1 res.literals bt.1 (by decide)
  have uLift : ∀j,j ≤ cu → ∀r,(runFrom splitProgram A tape v j).naturals r ≤ M^(2^64):=
    fun j hj r=>(uPrefix j hj r).trans (Nat.le_self_pow (by decide) M)
  have rLift : ∀j,j ≤ cr → ∀r,(runFrom splitProgram A tape w j).naturals r ≤ M^(2^64):=
    fun j hj r=>(rPrefix j hj r).trans (Nat.le_self_pow (by decide) M)
  have b5:=prefix_naturals_append A tape a t ct 1 (M^(2^64)) rfl bt.2 lastBound
  have b4:=prefix_naturals_append A tape r a 5 (ct+1) (M^(2^64)) rfl ba.2 b5
  have b3:=prefix_naturals_append A tape w r cr (5+(ct+1)) (M^(2^64)) rfl rLift b4
  have b2:=prefix_naturals_append A tape u w 6 (cr+(5+(ct+1))) (M^(2^64)) rfl bw.2 b3
  have b1:=prefix_naturals_append A tape v u cu (6+(cr+(5+(ct+1)))) (M^(2^64)) rfl uLift b2
  have full:=prefix_naturals_append A tape s v 6 (cu+(6+(cr+(5+(ct+1))))) (M^(2^64)) rfl bv.2 b1
  have execution : runFrom splitProgram A tape s (6+(cu+(6+(cr+(5+(ct+1))))))=z:=by
    rw [Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,Operational.runFrom_add,finish]
  refine ⟨6+(cu+(6+(cr+(5+(ct+1))))),by dsimp [ct];nlinarith,?_⟩
  rw [execution]
  refine ⟨frame,rfl,split_threshold_context_call s z b p used h frame,tvalue,?_,bt.1,full,?_⟩
  · have st:=runFrom_storageInvariant splitProgram A tape s storage (6+(cu+(6+(cr+(5+(ct+1))))))
    rwa [execution] at st
  · intro addr ha
    exact (tout addr ha).trans ((congrFun amem addr).trans ((congrFun rmem addr).trans
      ((congrFun wmem addr).trans ((congrFun umem addr).trans (congrFun vmem addr)))))


end SchurFormal.LocalSplitVM
