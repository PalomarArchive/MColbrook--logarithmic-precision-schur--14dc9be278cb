module
public import Schur.BFSRankMarkerPartition
public import Schur.SubdivisionEntryBudget
public section
namespace SchurFormal.BFSPhysical
open SchurFormal.Operational SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The all-path controller needs orders and physical boundary markers. Cell
geometry is only needed in the separate successful-value argument. -/
structure MarkerPartition (memory : ℕ→BinaryFloat) (n marker : ℕ)
    (nodes : List BlockNode) : Prop where
  positive : PositiveNodes nodes
  order_sum : (nodes.map BlockNode.order).sum=n
  markers : ∀i,i≤n → (realValue (memory (marker+i))=0 ↔ partitionMarker nodes n i=false)

theorem PhysicalPartition.toMarkerPartition (memory : ℕ→BinaryFloat) (n marker cells : ℕ)
    (nodes : List BlockNode) (h : PhysicalPartition memory n marker cells nodes) :
    MarkerPartition memory n marker nodes := ⟨h.positive,h.order_sum,h.markers⟩

theorem MarkerPartition.memory_frame (memory after : ℕ→BinaryFloat) (n marker : ℕ)
    (nodes : List BlockNode) (h : MarkerPartition memory n marker nodes)
    (frame : ∀i,i≤n → after (marker+i)=memory (marker+i)) :
    MarkerPartition after n marker nodes := by
  refine ⟨h.positive,h.order_sum,?_⟩
  intro i hi
  rw [frame i hi]
  exact h.markers i hi

theorem MarkerPartition.length_le (memory : ℕ→BinaryFloat) (n marker : ℕ)
    (nodes : List BlockNode) (h : MarkerPartition memory n marker nodes) : nodes.length≤n :=
  positive_nodes_length_le nodes n h.positive h.order_sum

theorem MarkerPartition.parent_bound (memory : ℕ→BinaryFloat) (n marker : ℕ)
    (pre post : List BlockNode) (node : BlockNode)
    (h : MarkerPartition memory n marker (pre++node::post)) :
    0<node.order ∧ (pre.map BlockNode.order).sum+node.order≤n := by
  refine ⟨h.positive node (by simp),?_⟩
  have total:=h.order_sum
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at total
  omega

theorem MarkerPartition.refined (memory after : ℕ→BinaryFloat) (n marker : ℕ)
    (pre post : List BlockNode) (node : BlockNode) (horizontal : Bool) (rank : Fin (node.order+1))
    (h : MarkerPartition memory n marker (pre++node::post))
    (markers : ∀i,i≤n → (realValue (after (marker+i))=0 ↔
      partitionMarker (pre++splitChildren node horizontal rank++post) n i=false)) :
    MarkerPartition after n marker (pre++splitChildren node horizontal rank++post) := by
  obtain ⟨hp,hs⟩:=refined_partition pre post node horizontal rank n h.positive h.order_sum
  exact ⟨hp,hs,markers⟩

#print axioms PhysicalPartition.toMarkerPartition
#print axioms MarkerPartition.memory_frame
#print axioms MarkerPartition.length_le
#print axioms MarkerPartition.parent_bound
#print axioms MarkerPartition.refined
end SchurFormal.BFSPhysical
