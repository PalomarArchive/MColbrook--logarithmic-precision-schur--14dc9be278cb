module
public import Schur.CellEndpointProgram
public import Schur.MarkerStoreProgram
public import Schur.SubroutineReturnBounds
public section
namespace SchurFormal.Operational
open NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

theorem linked_endpoint_natural_bounds {Q:Program}
    (e:SubroutineEmbedding CellEndpointVM.endpointProgram Q)
    (hactive:∀pc,pc≠15 → e.active pc)
    {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState Q) (base leader M:ℕ) (horizontal lower:Bool)
    (hpc:s.pc=e.labels 0) (hs:s.status=.running)
    (hh:s.naturals (e.naturals 3)=if horizontal then 1 else 0)
    (hl:s.naturals (e.naturals 4)=if lower then 1 else 0)
    (hb:s.naturals (e.naturals 5)=base) (hn:s.naturals (e.naturals 6)=leader)
    (hM:4≤M) (hNat:∀r,s.naturals r≤M) (hend:base+4*leader+3≤M):
    (∀t,t≤10 → ∀r,(runFrom Q A tape s t).naturals r≤M^(2^10)) ∧
      ∀r,(runFrom Q A tape s 10).naturals r≤M:=by
  let src:=projectState e.toRegisterEmbedding 0 s
  have hsrcNat:∀r,src.naturals r≤M:=fun r=>hNat (e.naturals r)
  have hRun:=CellEndpointVM.endpoint_steps A tape src base leader horizontal lower rfl hs hh hl hb hn
  have hStatus:(runFrom CellEndpointVM.endpointProgram A tape src 10).status=.running:=by
    rw [hRun]
    exact hs
  constructor
  · exact subroutine_prefix_naturals_bound e 15 0 rfl hactive A tape s 10 (M^(2^10)) hpc hStatus
      (fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M))
      (CellEndpointVM.endpoint_prefix_naturals A tape src M hM hsrcNat)
  · apply subroutine_return_naturals_bound e 15 0 rfl hactive A tape s 10 M hpc hStatus hNat
    rw [hRun]
    exact CellEndpointVM.endpointAfter_naturals_reset src base leader M horizontal lower hM hsrcNat hend

theorem linked_marker_natural_bounds {Q:Program}
    (e:SubroutineEmbedding MarkerStoreVM.markerProgram Q)
    (hactive:∀pc,pc≠3 → e.active pc)
    {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState Q) (base start rank M:ℕ)
    (hpc:s.pc=e.labels 0) (hs:s.status=.running)
    (hb:s.naturals (e.naturals 3)=base) (hstart:s.naturals (e.naturals 4)=start)
    (hr:s.naturals (e.naturals 5)=rank)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hend:base+start+rank≤M):
    (∀t,t≤3 → ∀r,(runFrom Q A tape s t).naturals r≤M^(2^3)) ∧
      ∀r,(runFrom Q A tape s 3).naturals r≤M:=by
  let src:=projectState e.toRegisterEmbedding 0 s
  have hsrcNat:∀r,src.naturals r≤M:=fun r=>hNat (e.naturals r)
  have hRun:=MarkerStoreVM.marker_steps A tape src base start rank rfl hs hb hstart hr
  have hStatus:(runFrom MarkerStoreVM.markerProgram A tape src 3).status=.running:=by
    rw [hRun]
    exact hs
  have literal:NativeLiteralBound MarkerStoreVM.markerProgram M:=by
    intro pc dst value next hc
    fin_cases pc <;> simp only [MarkerStoreVM.markerProgram] at hc <;> cases hc
  constructor
  · exact subroutine_prefix_naturals_bound e 3 0 rfl hactive A tape s 3 (M^(2^3)) hpc hStatus
      (fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M))
      (runFrom_prefix_naturals_bound A tape src M 3 hM literal hsrcNat)
  · apply subroutine_return_naturals_bound e 3 0 rfl hactive A tape s 3 M hpc hStatus hNat
    rw [hRun]
    exact MarkerStoreVM.markerAfter_naturals_reset src base start rank M hsrcNat hend

end SchurFormal.Operational
