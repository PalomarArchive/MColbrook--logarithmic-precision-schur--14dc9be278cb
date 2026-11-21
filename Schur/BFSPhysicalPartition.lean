module
public import Schur.BFSStoredCells
public section
namespace SchurFormal.BFSPhysical
open SchurFormal.Operational SubdivisionValue CellStorage CopyVM CellSubdivision
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

structure PhysicalPartition (memory : ℕ→BinaryFloat) (n marker cells : ℕ)
    (nodes : List BlockNode) : Prop where
  positive : PositiveNodes nodes
  order_sum : (nodes.map BlockNode.order).sum=n
  markers : ∀i,i≤n → (realValue (memory (marker+i))=0 ↔ partitionMarker nodes n i=false)
  cells : StoredCells memory cells 0 nodes

/-- The physical copy/cut/marker operations represent exactly the two children of a parent. -/
theorem physicalPartition_nontrivial (s : MachineState copyProgram) (n marker cells : ℕ)
    (pre post : List BlockNode) (node : BlockNode) (rank : ℕ)
    (horizontal : Bool) (cut one : BinaryFloat)
    (h : PhysicalPartition s.memory n marker cells (pre++node::post))
    (hrank : 0<rank) (hfull : rank<node.order)
    (hsep : cells+4*n≤marker ∨ marker+n+1≤cells)
    (hone : realValue one≠0) (hcut : realValue cut=node.cell.midpoint horizontal) :
    let start := (pre.map BlockNode.order).sum
    let lower : BlockNode := ⟨rank,node.cell.bisect horizontal true⟩
    let upper : BlockNode := ⟨node.order-rank,node.cell.bisect horizontal false⟩
    let m₀ := (copyAfter s (cellCopyConfig cells start (start+rank))).memory
    let m₁ := bisectStoredCell m₀ cells start horizontal true cut
    let m₂ := bisectStoredCell m₁ cells (start+rank) horizontal false cut
    let m₃ := Function.update m₂ (marker+start+rank) one
    PhysicalPartition m₃ n marker cells (pre++lower::upper::post) := by
  dsimp only
  let start := (pre.map BlockNode.order).sum
  let lower : BlockNode := ⟨rank,node.cell.bisect horizontal true⟩
  let upper : BlockNode := ⟨node.order-rank,node.cell.bisect horizontal false⟩
  let m₀ := (copyAfter s (cellCopyConfig cells start (start+rank))).memory
  let m₁ := bisectStoredCell m₀ cells start horizontal true cut
  let m₂ := bisectStoredCell m₁ cells (start+rank) horizontal false cut
  let m₃ := Function.update m₂ (marker+start+rank) one
  have htotal : start+node.order+(post.map BlockNode.order).sum=n := by
    simpa only [start,List.map_append,List.sum_append,List.map_cons,List.sum_cons,Nat.add_assoc] using h.order_sum
  have hstart : start<n := by omega
  have hchild : start+rank<n := by omega
  have hParent : storedCell s.memory cells start=node.cell := by
    simpa only [Nat.zero_add] using storedCells_parent s.memory cells 0 pre post node h.cells
  have hcut' : realValue cut=(storedCell s.memory cells start).midpoint horizontal := by
    rw [hParent]
    exact hcut
  obtain ⟨hLower,hUpper⟩ := copied_bisected_marked_children s cells marker n start rank horizontal cut one
    hrank hstart hchild hchild.le hsep hcut'
  have hLower' : storedCell m₃ cells start=lower.cell := by
    change storedCell m₃ cells start=(node.cell.bisect horizontal true)
    simpa only [hParent] using hLower
  have hUpper' : storedCell m₃ cells (start+rank)=upper.cell := by
    change storedCell m₃ cells (start+rank)=(node.cell.bisect horizontal false)
    simpa only [hParent] using hUpper
  constructor
  · intro next hm
    rcases List.mem_append.mp hm with hm|hm
    · exact h.positive next (List.mem_append.mpr (Or.inl hm))
    · rcases List.mem_cons.mp hm with rfl|hm
      · exact hrank
      · rcases List.mem_cons.mp hm with rfl|hm
        · change 0<node.order-rank
          omega
        · exact h.positive next (by simp [hm])
  · simpa only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,lower,upper,Nat.add_assoc] using
      (show (pre.map BlockNode.order).sum+rank+(node.order-rank)+(post.map BlockNode.order).sum=n by omega)
  · apply marker_store_split m₂ marker n pre post node lower upper rank rfl rfl hrank hfull one hone
    intro i hi
    have hMark : m₂ (marker+i)=s.memory (marker+i) :=
      copied_bisected_markers s cells marker n start rank horizontal cut hstart hchild hsep i hi
    rw [hMark]
    exact h.markers i hi
  · apply storedCells_split s.memory m₃ cells 0 n pre post node lower upper rank h.positive
      (by simpa only [Nat.zero_add] using h.order_sum) h.cells rfl rfl hrank hfull
      (by simpa only [Nat.zero_add] using hLower') (by simpa only [Nat.zero_add] using hUpper')
    intro leader hleader hneStart hneChild
    exact copied_bisected_marked_other s cells marker n start rank leader horizontal cut one
      hleader hchild.le hsep (by simpa only [start,Nat.zero_add] using hneStart)
      (by simpa only [start,Nat.zero_add] using hneChild)

end SchurFormal.BFSPhysical
