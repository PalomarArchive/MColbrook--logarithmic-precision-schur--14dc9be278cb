module

public import Schur.QRApplyProgram
public import Schur.QRCopyFrame

public section
namespace SchurFormal.QRApplyVM
open SchurFormal.QRReverseVM SchurFormal.CopyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def applyRightBase (width work : ℕ) : ℕ := work+2*width
@[expose] def applyOutBase (width work : ℕ) : ℕ := applyRightBase width work+2*width*width
@[expose] def applyWorkspaceEnd (width work : ℕ) : ℕ := applyOutBase width work+2*width

theorem strided_component_lt_end (base stride width i c : ℕ)
    (hi : i<width) (hc : c<stride) :
    base+stride*i+c<base+stride*width := by
  have hmul : stride*i+stride≤stride*width := by
    simpa only [Nat.mul_add,Nat.mul_one] using
      Nat.mul_le_mul_left stride (show i+1≤width by omega)
  omega

theorem bufferDisjoint_of_end_le (width source stride target targetStride : ℕ)
    (hs : 2≤stride) (hsep : source+stride*width≤target) :
    ReverseBuffersDisjoint width source stride target targetStride := by
  intro i hi j hj c hc d hd
  have hl := strided_component_lt_end source stride width i c hi (by omega)
  omega

structure ApplyLayout (width w y work : ℕ) : Prop where
  positive : 1≤width
  column_before_vector : y+2*width*width≤w
  vector_before_workspace : w+2*width≤work

theorem apply_reverseW_disjoint (width w y work : ℕ) (h : ApplyLayout width w y work) :
    ReverseBuffersDisjoint width w 2 work 2 :=
  bufferDisjoint_of_end_le width w 2 work 2 (by decide) h.vector_before_workspace

theorem apply_reverseY_disjoint (width w y work : ℕ) (h : ApplyLayout width w y work) :
    ReverseBuffersDisjoint width y (2*width) (applyRightBase width work) (2*width) := by
  apply bufferDisjoint_of_end_le
  · have hp := h.positive
    omega
  · unfold applyRightBase
    have hy := h.column_before_vector
    have hw := h.vector_before_workspace
    omega

theorem apply_axpyW_disjoint (width w y work : ℕ) (h : ApplyLayout width w y work) :
    ReverseBuffersDisjoint width w 2 (applyOutBase width work) 2 := by
  apply bufferDisjoint_of_end_le width w 2 _ 2 (by decide)
  unfold applyOutBase applyRightBase
  have hw := h.vector_before_workspace
  omega

theorem apply_axpyY_disjoint (width w y work : ℕ) (h : ApplyLayout width w y work) :
    ReverseBuffersDisjoint width y (2*width) (applyOutBase width work) 2 := by
  apply bufferDisjoint_of_end_le
  · have hp := h.positive
    omega
  · unfold applyOutBase applyRightBase
    have hy := h.column_before_vector
    have hw := h.vector_before_workspace
    omega

@[expose] def applyCopyConfig (width y work : ℕ) : Config where
  rows := width
  cols := 1
  source := applyOutBase width work
  target := y
  sourceStride := 1
  targetStride := width
  sourceRow := 0
  sourceCol := 0
  targetRow := 0
  targetCol := 0

theorem apply_copy_separated (width w y work : ℕ) (h : ApplyLayout width w y work) :
    Separated (applyCopyConfig width y work) := by
  apply separated_of_target_before_source
  · simpa [applyCopyConfig] using h.positive
  · dsimp [applyCopyConfig,applyOutBase,applyRightBase]
    simp only [Nat.zero_add]
    have hy := h.column_before_vector
    have hw := h.vector_before_workspace
    omega

theorem apply_copy_outside (width y work a : ℕ) :
    (∀ j<width,a≠y+2*width*j ∧ a≠y+2*width*j+1) →
      CopyOutside (applyCopyConfig width y work) a := by
  intro h i hi j hj
  have hj0 : j=0 := by change j<1 at hj;omega
  subst j
  simpa [applyCopyConfig,targetAddress,MultiplyVM.address,
    Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,Nat.add_comm] using h i hi

end SchurFormal.QRApplyVM
