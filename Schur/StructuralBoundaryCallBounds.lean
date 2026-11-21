module
public import Schur.StructuralReset
public import Schur.SubroutineReturnBounds
public import Schur.ActiveReturnUnique
public section
namespace SchurFormal.Operational
open NativeControl.Compiler BoundaryScanVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536

theorem linked_boundary_natural_bounds {Q:Program}
    (e:SubroutineEmbedding boundaryScanProgram Q) (hactive:∀pc,pc≠15 → e.active pc)
    {inputOrder cap:ℕ} (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:FairBitTape cap)
    (s:MachineState Q) (n marker start stop M steps:ℕ)
    (hpc:s.pc=e.labels 0) (hs:s.status=.running)
    (hn:s.naturals (e.naturals 0)=n) (hm:s.naturals (e.naturals 3)=marker)
    (hstart:s.naturals (e.naturals 4)=start) (hreal:realValue (s.reals (e.reals 0))=0)
    (hlo:start<stop) (hhi:stop≤n)
    (hzero:∀j,start<j → j<stop → realValue (s.memory (marker+j))=0)
    (hnonzero:realValue (s.memory (marker+stop))≠0)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hnBound:n+1≤M) (haddr:marker+n≤M)
    (hReturn:(runFrom boundaryScanProgram A tape (projectState e.toRegisterEmbedding 0 s) steps).pc=15)
    (hStatus:(runFrom boundaryScanProgram A tape (projectState e.toRegisterEmbedding 0 s) steps).status=.running):
    (∀t,t≤steps → ∀r,(runFrom Q A tape s t).naturals r≤M^(2^6)) ∧
      ∀r,(runFrom Q A tape s steps).naturals r≤M:=by
  let src:=projectState e.toRegisterEmbedding 0 s
  have init:∀r,src.naturals r≤M:=fun r=>hNat (e.naturals r)
  have scan:=scan_steps A tape src n marker start stop rfl hs hn hm hstart hreal hlo hhi hzero hnonzero
  let exactSteps:=5*(stop-(start+1))+9
  have exactPC:(runFrom boundaryScanProgram A tape src exactSteps).pc=15:=by
    rw [scan]
    exact (scanAfter_frame src marker start stop).1
  have exactStatus:(runFrom boundaryScanProgram A tape src exactSteps).status=.running:=by
    rw [scan]
    exact (scanAfter_frame src marker start stop).2.2.2.2.2.2.trans hs
  have equalClock:=active_return_time_unique A tape src 15 8 rfl exactSteps steps
    exactPC exactStatus hReturn hStatus
  have value:runFrom boundaryScanProgram A tape src steps=scanAfter src marker start stop:=by
    rw [←equalClock]
    exact scan
  obtain ⟨chosen,hChosen,chosenPC,chosenStatus,through,avoids⟩:=boundary_entry_prefix_naturals
    A tape src n marker start M rfl hs hn hm hstart hreal (by omega) hM init hnBound haddr
  have clock:=active_return_time_unique A tape src 15 8 rfl chosen steps chosenPC chosenStatus hReturn hStatus
  subst chosen
  constructor
  · apply subroutine_prefix_naturals_bound e 15 8 rfl hactive A tape s steps
      (M^(2^6)) hpc hStatus
    · exact fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact through
  · apply subroutine_return_naturals_bound e 15 8 rfl hactive A tape s steps M hpc hStatus hNat
    rw [value]
    exact scanAfter_naturals_reset src n marker start stop M hM init hlo hhi hnBound haddr

end SchurFormal.Operational
