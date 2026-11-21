module
public import Schur.BFSPhysicalPartition
public section
namespace SchurFormal.BFSPhysical
open SchurFormal.Operational SubdivisionValue CellStorage
set_option backward.isDefEq.respectTransparency false

theorem physicalPartition_transfer (memory memory' : ℕ→BinaryFloat) (n marker cells : ℕ)
    (nodes : List BlockNode) (h : PhysicalPartition memory n marker cells nodes)
    (hMarkers : ∀i,i≤n → memory' (marker+i)=memory (marker+i))
    (hCells : ∀leader,leader<n → storedCell memory' cells leader=storedCell memory cells leader) :
    PhysicalPartition memory' n marker cells nodes := by
  refine ⟨h.positive,h.order_sum,?_,?_⟩
  · intro i hi
    rw [hMarkers i hi]
    exact h.markers i hi
  · apply storedCells_transfer memory memory' cells 0 nodes h.positive h.cells
    intro leader hlo hhi
    exact hCells leader (by simpa only [h.order_sum,Nat.zero_add] using hhi)

theorem physicalPartition_memory_frame (memory memory' : ℕ→BinaryFloat) (n marker cells : ℕ)
    (nodes : List BlockNode) (h : PhysicalPartition memory n marker cells nodes)
    (hFrame : ∀addr,(cells≤addr ∧ addr<cells+4*n) ∨ (marker≤addr ∧ addr≤marker+n) →
      memory' addr=memory addr) :
    PhysicalPartition memory' n marker cells nodes := by
  apply physicalPartition_transfer memory memory' n marker cells nodes h
  · intro i hi
    exact hFrame (marker+i) (Or.inr ⟨by omega,by omega⟩)
  · intro leader hleader
    unfold storedCell
    congr 1
    all_goals
      apply congrArg realValue
      apply hFrame
      left
      constructor <;> omega

end SchurFormal.BFSPhysical
