module
public import Schur.MainHeapEnvelope
public import Schur.RequestedVMFormation
public import Schur.RootInitializationPartition
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem main_root_memory_layout (n:ℕ) (hn:1≤n):
    BFSHeap.base n .basis+2*n*n≤BFSHeap.base n .cells ∧
    BFSHeap.base n .cells+4≤BFSHeap.base n .markers:=by
  have basis:=BFSHeap.region_separated n .basis .cells (by decide)
  have cells:=BFSHeap.region_separated n .cells .markers (by decide)
  simp only [BFSHeap.length] at basis cells
  exact ⟨basis,by nlinarith only [cells,hn]⟩

theorem root_native_heap_room (n M:ℕ) (heap:BFSHeap.capacity n+1≤M):
    BFSHeap.base n .markers+n≤M ∧ 2*(n+1)≤M ∧
    BFSHeap.base n .basis+2*(n+1)*n≤M ∧ BFSHeap.base n .cells+3≤M:=by
  have square:1≤(n+1)^2:=by
    have positive:0<(n+1)^2:=by positivity
    omega
  norm_num [BFSHeap.capacity,BFSHeap.base,BFSHeap.slot,BFSHeap.stride] at heap ⊢
  repeat' constructor
  all_goals nlinarith only [heap,square]

theorem main_root_native_layout (n kd kp:ℕ) (hv:Valid n kd kp):
    BFSHeap.base n .markers+n≤mainNativeEnvelope n kd kp ∧
    2*(n+1)≤mainNativeEnvelope n kd kp ∧
    BFSHeap.base n .basis+2*(n+1)*n≤mainNativeEnvelope n kd kp ∧
    BFSHeap.base n .cells+3≤mainNativeEnvelope n kd kp:=
  root_native_heap_room n (mainNativeEnvelope n kd kp) (main_envelope_heap_capacity n kd kp hv)

theorem main_root_grid_domain (n kd kp:ℕ) (hv:Valid n kd kp):
    1≤(requestParameters n kd kp).H ∧
    (requestParameters n kd kp).H+(requestParameters n kd kp).mG+4≤requestedPrecision n kd kp:=by
  have depth:=(valid_parameters_domain n kd kp hv).depth_positive
  change 0<2*(requestParameters n kd kp).H at depth
  exact ⟨by omega,requested_grid_representation n kd kp _ le_rfl⟩

end SchurFormal.MainVM
