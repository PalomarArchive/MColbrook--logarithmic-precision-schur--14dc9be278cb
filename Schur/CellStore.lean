module
public import Schur.CellStorage
public section
namespace SchurFormal.CellStorage
open SchurFormal.Operational CopyVM CellSubdivision
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

@[expose] def cutField (horizontal lower : Bool) : ℕ :=
  if horizontal then (if lower then 3 else 2) else (if lower then 1 else 0)

@[expose] noncomputable def bisectStoredCell (memory : ℕ→BinaryFloat)
    (base leader : ℕ) (horizontal lower : Bool) (cut : BinaryFloat) : ℕ→BinaryFloat :=
  Function.update memory (base+4*leader+cutField horizontal lower) cut

theorem cutField_lt_four (horizontal lower : Bool) : cutField horizontal lower < 4 := by
  cases horizontal <;> cases lower <;> decide

theorem storedCell_bisect (memory : ℕ→BinaryFloat) (base leader : ℕ)
    (horizontal lower : Bool) (cut : BinaryFloat)
    (hcut : realValue cut=(storedCell memory base leader).midpoint horizontal) :
    storedCell (bisectStoredCell memory base leader horizontal lower cut) base leader=
      (storedCell memory base leader).bisect horizontal lower := by
  cases horizontal <;> cases lower
  all_goals
    unfold bisectStoredCell cutField storedCell Cell.bisect
    simp only [Bool.false_eq_true,ite_false,ite_true]
    congr 1
    all_goals simp [Function.update_apply]
    all_goals exact hcut

theorem storedCell_bisect_other (memory : ℕ→BinaryFloat) (base leader other : ℕ)
    (horizontal lower : Bool) (cut : BinaryFloat) (hne : other≠leader) :
    storedCell (bisectStoredCell memory base leader horizontal lower cut) base other=
      storedCell memory base other := by
  have hf := cutField_lt_four horizontal lower
  unfold storedCell bisectStoredCell
  congr 1
  all_goals
    apply congrArg realValue
    rw [Function.update_of_ne]
    omega

theorem copied_bisected_children (s : MachineState copyProgram) (base start r : ℕ)
    (hr : 0 < r) (horizontal : Bool) (cut : BinaryFloat)
    (hcut : realValue cut=(storedCell s.memory base start).midpoint horizontal) :
    let memory₁ := (copyAfter s (cellCopyConfig base start (start+r))).memory
    let memory₂ := bisectStoredCell memory₁ base start horizontal true cut
    let memory₃ := bisectStoredCell memory₂ base (start+r) horizontal false cut
    storedCell memory₃ base start=(storedCell s.memory base start).bisect horizontal true ∧
      storedCell memory₃ base (start+r)=(storedCell s.memory base start).bisect horizontal false := by
  dsimp only
  let memory₁ := (copyAfter s (cellCopyConfig base start (start+r))).memory
  let memory₂ := bisectStoredCell memory₁ base start horizontal true cut
  have hleft : storedCell memory₁ base start=storedCell s.memory base start :=
    copyAfter_storedCell_other s base start (start+r) start (by omega)
  have hright : storedCell memory₁ base (start+r)=storedCell s.memory base start :=
    copyAfter_storedCell s base start (start+r) (by omega)
  have hmid : storedCell memory₂ base (start+r)=storedCell s.memory base start := by
    rw [storedCell_bisect_other memory₁ base start (start+r) horizontal true cut (by omega),hright]
  constructor
  · rw [storedCell_bisect_other memory₂ base (start+r) start horizontal false cut (by omega)]
    rw [storedCell_bisect memory₁ base start horizontal true cut (by rw [hleft]; exact hcut),hleft]
  · rw [storedCell_bisect memory₂ base (start+r) horizontal false cut (by rw [hmid]; exact hcut),hmid]

theorem copied_bisected_other (s : MachineState copyProgram) (base start r other : ℕ)
    (horizontal : Bool) (cut : BinaryFloat) (hstart : other≠start) (hother : other≠start+r) :
    let memory₁ := (copyAfter s (cellCopyConfig base start (start+r))).memory
    let memory₂ := bisectStoredCell memory₁ base start horizontal true cut
    let memory₃ := bisectStoredCell memory₂ base (start+r) horizontal false cut
    storedCell memory₃ base other=storedCell s.memory base other := by
  dsimp only
  rw [storedCell_bisect_other _ base (start+r) other horizontal false cut hother,
    storedCell_bisect_other _ base start other horizontal true cut hstart,
    copyAfter_storedCell_other s base start (start+r) other hother]
end SchurFormal.CellStorage
