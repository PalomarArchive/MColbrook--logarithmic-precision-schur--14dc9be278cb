module
public import Schur.BFSCellMutation
public section
namespace SchurFormal.CellStorage
open SchurFormal.Operational CopyVM
set_option backward.isDefEq.respectTransparency false

theorem bisectStoredCell_outside (memory : ℕ → BinaryFloat) (base n leader : ℕ)
    (horizontal lower : Bool) (cut : BinaryFloat) (hleader : leader<n)
    (a : ℕ) (ha : a<base ∨ base+4*n ≤ a) :
    bisectStoredCell memory base leader horizontal lower cut a=memory a := by
  have hf := cutField_lt_four horizontal lower
  apply Function.update_of_ne
  omega

theorem cellCopy_outside (s : MachineState copyProgram) (base n source target : ℕ)
    (htarget : target<n) (a : ℕ) (ha : a<base ∨ base+4*n ≤ a) :
    (copyAfter s (cellCopyConfig base source target)).memory a=s.memory a := by
  apply copyAfter_memory_outside_all
  intro i hi j hj e
  change i<1 at hi
  change j<2 at hj
  have he := e.isLt
  simp only [targetAddress,cellCopyConfig,MultiplyVM.address]
  omega

theorem copied_bisected_marked_outside (s : MachineState copyProgram)
    (base marker n start rank : ℕ) (horizontal : Bool) (cut one : BinaryFloat)
    (hstart : start<n) (hchild : start+rank<n) (a : ℕ)
    (ha : a<base ∨ base+4*n ≤ a) (hm : a<marker ∨ marker+n<a) :
    let m₀ := (copyAfter s (cellCopyConfig base start (start+rank))).memory
    let m₁ := bisectStoredCell m₀ base start horizontal true cut
    let m₂ := bisectStoredCell m₁ base (start+rank) horizontal false cut
    (Function.update m₂ (marker+start+rank) one) a=s.memory a := by
  dsimp only
  rw [Function.update_of_ne (show a≠marker+start+rank by omega)]
  rw [bisectStoredCell_outside _ base n (start+rank) horizontal false cut hchild a ha,
    bisectStoredCell_outside _ base n start horizontal true cut hstart a ha,
    cellCopy_outside s base n start (start+rank) hchild a ha]

end SchurFormal.CellStorage
