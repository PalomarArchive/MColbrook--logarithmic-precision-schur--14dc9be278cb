module

public import Schur.QRVectorRefinement

public section
namespace SchurFormal.QRApplyVM
open SchurFormal.QRAxpyVM
set_option autoImplicit false

theorem qr_roundComplexMul_zero_left (b : ℕ) (z : ℂ) : roundComplexMul b 0 z=0 := by
  apply Complex.ext <;> simp [roundComplexMul,roundComplex,roundBits,realValue,floatZero]

theorem reflector_zero_buffer (b : ℕ) (hb : 2≤b) (width base stride : ℕ)
    (memory : ℕ → BinaryFloat)
    (hfit : ∀ i<width,fitsPrecision b (memory (base+stride*i)) ∧
      fitsPrecision b (memory (base+stride*i+1))) :
    qrRoundedReflectorApply b (0 : EuclideanSpace ℂ (Fin width))
      (axpyBufferVector width memory base stride)=axpyBufferVector width memory base stride := by
  ext i
  change roundComplex b (axpyComplexAt memory base stride i.val -
    roundComplexMul b 0 (2*qrRoundedInner b 0 (axpyBufferVector width memory base stride))) =
      axpyComplexAt memory base stride i.val
  rw [qr_roundComplexMul_zero_left,sub_zero]
  exact roundComplex_stored_exact b hb _ _ (hfit i.val i.isLt).1 (hfit i.val i.isLt).2

end SchurFormal.QRApplyVM
