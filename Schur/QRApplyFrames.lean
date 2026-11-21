module

public import Schur.QRApplyLayout

public section
namespace SchurFormal.QRApplyVM
open SchurFormal.QRAxpyVM SchurFormal.QRReverseVM SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def ScratchFrame (width work : ℕ) (initial current : ℕ → BinaryFloat) : Prop :=
  ∀ a,a<work ∨ applyWorkspaceEnd width work≤a → current a=initial a

@[expose] def ApplyMemoryFrame (width y work : ℕ) (initial current : ℕ → BinaryFloat) : Prop :=
  ∀ a,(a<work ∨ applyWorkspaceEnd width work≤a) →
    (∀ j<width,a≠y+2*width*j ∧ a≠y+2*width*j+1) → current a=initial a

theorem scratchFrame_refl (width work : ℕ) (memory : ℕ → BinaryFloat) :
    ScratchFrame width work memory memory := fun _ _ => rfl

theorem scratchFrame_trans (width work : ℕ) (initial middle final : ℕ → BinaryFloat)
    (h1 : ScratchFrame width work initial middle) (h2 : ScratchFrame width work middle final) :
    ScratchFrame width work initial final := fun a ha => (h2 a ha).trans (h1 a ha)

theorem scratchFrame_of_strided_frame (width work base stride : ℕ)
    (initial current : ℕ → BinaryFloat)
    (hinside : ∀ j<width,∀ c<2,
      work≤base+stride*j+c ∧ base+stride*j+c<applyWorkspaceEnd width work)
    (hframe : ∀ a,(∀ j<width,a≠base+stride*j ∧ a≠base+stride*j+1) → current a=initial a) :
    ScratchFrame width work initial current := by
  intro a ha
  apply hframe
  intro j hj
  have h0 := hinside j hj 0 (by omega)
  have h1 := hinside j hj 1 (by omega)
  constructor <;> omega

theorem applyFrame_of_copy (width y work : ℕ) (initial middle final : ℕ → BinaryFloat)
    (hs : ScratchFrame width work initial middle)
    (hc : ∀ a,(∀ j<width,a≠y+2*width*j ∧ a≠y+2*width*j+1) → final a=middle a) :
    ApplyMemoryFrame width y work initial final :=
  fun a ha hout => (hc a hout).trans (hs a ha)

theorem left_component_inside (width work j c : ℕ) (hj : j<width) (hc : c<2) :
    work≤work+2*j+c ∧ work+2*j+c<applyWorkspaceEnd width work := by
  have hl := strided_component_lt_end work 2 width j c hj hc
  unfold applyWorkspaceEnd applyOutBase applyRightBase
  constructor <;> omega

theorem right_component_inside (width work j c : ℕ)
    (hm : 1≤width) (hj : j<width) (hc : c<2) :
    work≤applyRightBase width work+2*width*j+c ∧
      applyRightBase width work+2*width*j+c<applyWorkspaceEnd width work := by
  have hl := strided_component_lt_end (applyRightBase width work) (2*width) width j c hj (by omega)
  unfold applyWorkspaceEnd applyOutBase applyRightBase at *
  constructor <;> omega

theorem out_component_inside (width work j c : ℕ) (hj : j<width) (hc : c<2) :
    work≤applyOutBase width work+2*j+c ∧
      applyOutBase width work+2*j+c<applyWorkspaceEnd width work := by
  have hl := strided_component_lt_end (applyOutBase width work) 2 width j c hj hc
  unfold applyWorkspaceEnd applyOutBase applyRightBase at *
  constructor <;> omega

theorem scratchFrame_w_vector (width w y work : ℕ)
    (initial current : ℕ → BinaryFloat) (h : ApplyLayout width w y work)
    (hf : ScratchFrame width work initial current) :
    axpyBufferVector width current w 2=axpyBufferVector width initial w 2 := by
  ext i
  apply Complex.ext
  · change realValue (current (w+2*i.val))=realValue (initial (w+2*i.val))
    apply congrArg realValue
    apply hf _ (Or.inl _)
    have hl := strided_component_lt_end w 2 width i.val 0 i.isLt (by omega)
    have hw := h.vector_before_workspace
    omega
  · change realValue (current (w+2*i.val+1))=realValue (initial (w+2*i.val+1))
    apply congrArg realValue
    apply hf _ (Or.inl _)
    have hl := strided_component_lt_end w 2 width i.val 1 i.isLt (by omega)
    have hw := h.vector_before_workspace
    omega

theorem scratchFrame_y_vector (width w y work : ℕ)
    (initial current : ℕ → BinaryFloat) (h : ApplyLayout width w y work)
    (hf : ScratchFrame width work initial current) :
    axpyBufferVector width current y (2*width)=axpyBufferVector width initial y (2*width) := by
  have hm := h.positive
  ext i
  apply Complex.ext
  · change realValue (current (y+2*width*i.val))=realValue (initial (y+2*width*i.val))
    apply congrArg realValue
    apply hf _ (Or.inl _)
    have hl := strided_component_lt_end y (2*width) width i.val 0 i.isLt (by omega)
    have hy := h.column_before_vector
    have hw := h.vector_before_workspace
    omega
  · change realValue (current (y+2*width*i.val+1))=realValue (initial (y+2*width*i.val+1))
    apply congrArg realValue
    apply hf _ (Or.inl _)
    have hl := strided_component_lt_end y (2*width) width i.val 1 i.isLt (by omega)
    have hy := h.column_before_vector
    have hw := h.vector_before_workspace
    omega

theorem memoryComplex_row_zero (memory : ℕ → BinaryFloat) (base width j : ℕ) :
    memoryComplex memory base width 0 j=reverseComplexAt memory (base+2*j) := by
  simp [memoryComplex,address,reverseComplexAt,Nat.mul_comm,Nat.add_comm,Nat.add_assoc]

theorem memoryComplex_column_zero (memory : ℕ → BinaryFloat) (base width i : ℕ) :
    memoryComplex memory base width i 0=reverseComplexAt memory (base+2*width*i) := by
  simp [memoryComplex,address,reverseComplexAt,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc,
    Nat.add_comm,Nat.add_assoc]

end SchurFormal.QRApplyVM
