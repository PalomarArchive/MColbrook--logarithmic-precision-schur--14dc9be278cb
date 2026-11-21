module
public import Schur.MainSweepLayout
public import Schur.BFSSweepNaturalResources
public import Schur.MainHeapEnvelope
public section
namespace SchurFormal.MainVM
open Operational BFSLevelVM NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

theorem sweep_heap_region_room (n M:ℕ) (heap:BFSHeap.capacity n+1≤M) (r:BFSHeap.Region):
    BFSHeap.base n r+128*(n+1)^2+4≤M:=by
  have hsquare:1≤(n+1)^2:=by
    have positive:0<(n+1)^2:=by positivity
    omega
  have hslot:BFSHeap.slot r≤16:=by have hh:=BFSHeap.slot_lt r;omega
  have hbase:BFSHeap.base n r≤16*BFSHeap.stride n:=Nat.mul_le_mul_right _ hslot
  norm_num [BFSHeap.base,BFSHeap.capacity,BFSHeap.stride] at heap hbase ⊢
  nlinarith only [heap,hbase,hsquare]

@[expose] def main_suffix_heap_region (ss qs:Bool):SuffixBuffer→BFSHeap.Region
  | .schur=>if ss then .raw else .schur
  | .frame=>.frame
  | .basis=>if qs then .newBasis else .basis
  | .newBasis=>if qs then .basis else .newBasis
  | .adjoint=>.adjoint
  | .left=>.left
  | .raw=>if ss then .schur else .raw

@[expose] def suffixDataWithAddress (address : BFSHeap.Region → ℕ)
    (n : ℕ) (R : ℝ) (ss qs : Bool) : SuffixData where
  n := n
  schur := address (if ss then .raw else .schur)
  frame := address .frame
  markers := address .markers
  scratch := address .scratch
  left := address .left
  raw := address (if ss then .schur else .raw)
  basis := address (if qs then .newBasis else .basis)
  newBasis := address (if qs then .basis else .newBasis)
  adjoint := address .adjoint
  R := R

theorem suffix_address_abstract (address : BFSHeap.Region → ℕ)
    (n : ℕ) (R : ℝ) (ss qs : Bool) (i : SuffixBuffer) :
    suffixBase (suffixDataWithAddress address n R ss qs) i =
      address (main_suffix_heap_region ss qs i) := by
  cases i <;> rfl

theorem main_suffix_data_address_bridge (n : ℕ) (R : ℝ) (ss qs : Bool) :
    (mainSweepData n R ss qs).toSuffixData =
      suffixDataWithAddress (BFSHeap.base n) n R ss qs := by
  rfl

theorem main_suffix_heap_address (n : ℕ) (R : ℝ) (ss qs : Bool) (i : SuffixBuffer) :
    suffixBase (mainSweepData n R ss qs).toSuffixData i =
      BFSHeap.base n (main_suffix_heap_region ss qs i) :=
  (congrArg (fun data : SuffixData => suffixBase data i)
    (main_suffix_data_address_bridge n R ss qs)).trans
      (suffix_address_abstract (BFSHeap.base n) n R ss qs i)


theorem sweep_suffix_heap_resources (n M:ℕ) (R:ℝ) (ss qs:Bool)
    (hM:2≤M) (heap:BFSHeap.capacity n+1≤M):
    SuffixNaturalResources (mainSweepData n R ss qs).toSuffixData M:=by
  have room:=sweep_heap_region_room n M heap
  refine ⟨hM,?_,?_,?_⟩
  · intro i
    have h:=room (main_suffix_heap_region ss qs i)
    rw [main_suffix_heap_address]
    change BFSHeap.base n (main_suffix_heap_region ss qs i)+2*n*n+1≤M
    nlinarith only [h]
  · have h:=room .markers
    change BFSHeap.base n .markers+n+1≤M
    nlinarith only [h]
  · have h:=room .scratch
    change BFSHeap.base n .scratch+1≤M
    nlinarith only [h]

theorem main_sweep_suffix_resources (n kd kp:ℕ) (R:ℝ) (ss qs:Bool) (hv:Valid n kd kp):
    SuffixNaturalResources (mainSweepData n R ss qs).toSuffixData (mainNativeEnvelope n kd kp):=
  sweep_suffix_heap_resources n (mainNativeEnvelope n kd kp) R ss qs
    (by have h:=(main_envelope_basic n kd kp hv).1;omega) (main_envelope_heap_capacity n kd kp hv)

theorem sweep_heap_extra_resources (n M:ℕ) (R:ℝ) (ss qs:Bool) (heap:BFSHeap.capacity n+1≤M):
    let d:=mainSweepData n R ss qs
    d.cells+4*d.n+4≤M ∧ d.snapshot+d.n+1≤M ∧ d.compact+2*d.n*d.n+1≤M ∧
    d.localBasis+2*d.n*d.n+2*d.n+2≤M ∧ LocalSplitWorkspace.envelope d.workspace d.n≤M:=by
  have room:=sweep_heap_region_room n M heap
  refine ⟨?_,?_,?_,?_,?_⟩
  · have h:=room .cells
    change BFSHeap.base n .cells+4*n+4≤M
    nlinarith only [h]
  · have h:=room .snapshot
    change BFSHeap.base n .snapshot+n+1≤M
    nlinarith only [h]
  · have h:=room .compact
    change BFSHeap.base n .compact+2*n*n+1≤M
    nlinarith only [h]
  · have h:=room .localBasis
    change BFSHeap.base n .localBasis+2*n*n+2*n+2≤M
    nlinarith only [h]
  · have h:=room .workspace
    change BFSHeap.base n .workspace+128*(n+1)^2≤M
    omega

end SchurFormal.MainVM
