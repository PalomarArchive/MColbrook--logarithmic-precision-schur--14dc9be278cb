module
public import Schur.BFSPhysicalPartition
public import Schur.BFSStoredCellsReplace
public section
namespace SchurFormal.BFSPhysical
open SchurFormal.Operational SubdivisionValue CellStorage CellSubdivision
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem rowBlockStart_replace_order (pre post : List BlockNode) (node child : BlockNode)
    (horder : child.order=node.order) (offset i : ℕ) :
    rowBlockStart (pre++child::post) offset i=rowBlockStart (pre++node::post) offset i := by
  induction pre generalizing offset with
  | nil => simp only [List.nil_append,rowBlockStart,horder]
  | cons first pre ih => simp only [List.cons_append,rowBlockStart,ih]

theorem partitionMarker_replace_order (pre post : List BlockNode) (node child : BlockNode)
    (horder : child.order=node.order) (n i : ℕ) :
    partitionMarker (pre++child::post) n i=partitionMarker (pre++node::post) n i := by
  unfold partitionMarker boundaryMarker
  rw [rowBlockStart_replace_order pre post node child horder]

/-- An extreme rank changes a cell endpoint and preserves the existing marker partition. -/
theorem physicalPartition_extreme (memory : ℕ→BinaryFloat) (n marker cells : ℕ)
    (pre post : List BlockNode) (node : BlockNode) (horizontal lower : Bool) (cut : BinaryFloat)
    (h : PhysicalPartition memory n marker cells (pre++node::post))
    (hsep : cells+4*n≤marker ∨ marker+n+1≤cells)
    (hcut : realValue cut=node.cell.midpoint horizontal) :
    let start := (pre.map BlockNode.order).sum
    let child : BlockNode := ⟨node.order,node.cell.bisect horizontal lower⟩
    PhysicalPartition (bisectStoredCell memory cells start horizontal lower cut)
      n marker cells (pre++child::post) := by
  dsimp only
  let start := (pre.map BlockNode.order).sum
  let child : BlockNode := ⟨node.order,node.cell.bisect horizontal lower⟩
  let memory' := bisectStoredCell memory cells start horizontal lower cut
  have hnode : 0<node.order := h.positive node (by simp)
  have htotal : start+node.order+(post.map BlockNode.order).sum=n := by
    simpa only [start,List.map_append,List.sum_append,List.map_cons,List.sum_cons,Nat.add_assoc] using h.order_sum
  have hstart : start<n := by omega
  have hParent : storedCell memory cells start=node.cell := by
    simpa only [Nat.zero_add] using storedCells_parent memory cells 0 pre post node h.cells
  have hChild : storedCell memory' cells start=child.cell := by
    change storedCell (bisectStoredCell memory cells start horizontal lower cut) cells start=
      node.cell.bisect horizontal lower
    rw [storedCell_bisect memory cells start horizontal lower cut (by rw [hParent]; exact hcut),hParent]
  constructor
  · intro next hm
    rcases List.mem_append.mp hm with hm|hm
    · exact h.positive next (List.mem_append.mpr (Or.inl hm))
    · rcases List.mem_cons.mp hm with rfl|hm
      · exact hnode
      · exact h.positive next (by simp [hm])
  · simpa only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,child] using h.order_sum
  · intro i hi
    rw [partitionMarker_replace_order pre post node child rfl n i]
    have hMark : memory' (marker+i)=memory (marker+i) :=
      bisectStoredCell_marker memory cells marker n start i horizontal lower cut hstart hi hsep
    change realValue (memory' (marker+i))=0 ↔ partitionMarker (pre++node::post) n i=false
    rw [hMark]
    exact h.markers i hi
  · apply storedCells_replace memory memory' cells 0 n pre post node child h.positive
      (by simpa only [Nat.zero_add] using h.order_sum) h.cells rfl
      (by simpa only [Nat.zero_add] using hChild)
    intro leader hleader hne
    exact storedCell_bisect_other memory cells start leader horizontal lower cut
      (by simpa only [start,Nat.zero_add] using hne)

end SchurFormal.BFSPhysical
