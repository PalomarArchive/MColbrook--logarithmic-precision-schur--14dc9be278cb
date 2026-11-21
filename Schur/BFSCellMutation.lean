module
public import Schur.CellStore
public import Schur.CopyOutside
public import Schur.PartitionMarkerSplit
public section
namespace SchurFormal.CellStorage
open SchurFormal.Operational CopyVM SubdivisionValue CellSubdivision
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem bisectStoredCell_marker (memory : ℕ→BinaryFloat) (base marker n leader i : ℕ)
    (horizontal lower : Bool) (cut : BinaryFloat) (hleader : leader<n) (hi : i≤n)
    (hsep : base+4*n≤marker ∨ marker+n+1≤base) :
    bisectStoredCell memory base leader horizontal lower cut (marker+i)=memory (marker+i) := by
  have hf := cutField_lt_four horizontal lower
  apply Function.update_of_ne
  rcases hsep with hsep|hsep <;> omega

theorem cellCopy_marker (s : MachineState copyProgram) (base marker n start child i : ℕ)
    (hchild : child<n) (hi : i≤n) (hsep : base+4*n≤marker ∨ marker+n+1≤base) :
    (copyAfter s (cellCopyConfig base start child)).memory (marker+i)=s.memory (marker+i) := by
  apply copyAfter_memory_outside_all
  intro u hu v hv e
  have he := e.isLt
  change u<1 at hu
  change v<2 at hv
  dsimp only [targetAddress,cellCopyConfig,MultiplyVM.address]
  rcases hsep with hsep|hsep <;> omega

theorem storedCell_marker_update (memory : ℕ→BinaryFloat) (base marker n leader i : ℕ)
    (value : BinaryFloat) (hleader : leader<n) (hi : i≤n)
    (hsep : base+4*n≤marker ∨ marker+n+1≤base) :
    storedCell (Function.update memory (marker+i) value) base leader=storedCell memory base leader := by
  unfold storedCell
  congr 1
  all_goals
    apply congrArg realValue
    rw [Function.update_of_ne]
    rcases hsep with hsep|hsep <;> omega

theorem copied_bisected_markers (s : MachineState copyProgram) (base marker n start rank : ℕ)
    (horizontal : Bool) (cut : BinaryFloat) (hstart : start<n) (hchild : start+rank<n)
    (hsep : base+4*n≤marker ∨ marker+n+1≤base) :
    let m₀ := (copyAfter s (cellCopyConfig base start (start+rank))).memory
    let m₁ := bisectStoredCell m₀ base start horizontal true cut
    let m₂ := bisectStoredCell m₁ base (start+rank) horizontal false cut
    ∀i,i≤n→m₂ (marker+i)=s.memory (marker+i) := by
  dsimp only
  intro i hi
  rw [bisectStoredCell_marker _ base marker n (start+rank) i horizontal false cut hchild hi hsep,
    bisectStoredCell_marker _ base marker n start i horizontal true cut hstart hi hsep,
    cellCopy_marker s base marker n start (start+rank) i hchild hi hsep]

theorem copied_bisected_marked_children (s : MachineState copyProgram)
    (base marker n start rank : ℕ) (horizontal : Bool) (cut one : BinaryFloat)
    (hrank : 0<rank) (hstart : start<n) (hchild : start+rank<n) (hindex : start+rank≤n)
    (hsep : base+4*n≤marker ∨ marker+n+1≤base)
    (hcut : realValue cut=(storedCell s.memory base start).midpoint horizontal) :
    let m₀ := (copyAfter s (cellCopyConfig base start (start+rank))).memory
    let m₁ := bisectStoredCell m₀ base start horizontal true cut
    let m₂ := bisectStoredCell m₁ base (start+rank) horizontal false cut
    let m₃ := Function.update m₂ (marker+start+rank) one
    storedCell m₃ base start=(storedCell s.memory base start).bisect horizontal true ∧
      storedCell m₃ base (start+rank)=(storedCell s.memory base start).bisect horizontal false := by
  dsimp only
  have h := copied_bisected_children s base start rank hrank horizontal cut hcut
  dsimp only at h
  have haddr : marker+start+rank=marker+(start+rank) := by omega
  rw [haddr,storedCell_marker_update _ base marker n start (start+rank) one hstart hindex hsep,
    storedCell_marker_update _ base marker n (start+rank) (start+rank) one hchild hindex hsep]
  exact h

theorem copied_bisected_marked_other (s : MachineState copyProgram)
    (base marker n start rank other : ℕ) (horizontal : Bool) (cut one : BinaryFloat)
    (hother : other<n) (hindex : start+rank≤n)
    (hsep : base+4*n≤marker ∨ marker+n+1≤base)
    (hneStart : other≠start) (hneChild : other≠start+rank) :
    let m₀ := (copyAfter s (cellCopyConfig base start (start+rank))).memory
    let m₁ := bisectStoredCell m₀ base start horizontal true cut
    let m₂ := bisectStoredCell m₁ base (start+rank) horizontal false cut
    storedCell (Function.update m₂ (marker+start+rank) one) base other=storedCell s.memory base other := by
  dsimp only
  have haddr : marker+start+rank=marker+(start+rank) := by omega
  rw [haddr,storedCell_marker_update _ base marker n other (start+rank) one hother hindex hsep]
  exact copied_bisected_other s base start rank other horizontal cut hneStart hneChild

end SchurFormal.CellStorage
