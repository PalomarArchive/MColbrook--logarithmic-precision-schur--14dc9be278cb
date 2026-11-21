module

public import Schur.ExactRepresentation
public import Mathlib.Tactic

/-! Exact negation of stored floats. This is not oddness of the global rounder. -/

public section
namespace SchurFormal

@[expose] def floatNeg (x : BinaryFloat) : BinaryFloat := ⟨-x.significand, x.scale⟩

theorem floatNeg_fits (b : ℕ) (x : BinaryFloat) (hx : fitsPrecision b x) :
    fitsPrecision b (floatNeg x) := by
  simpa only [fitsPrecision, floatNeg, Int.natAbs_neg] using hx

theorem floatNeg_value (x : BinaryFloat) : realValue (floatNeg x) = -realValue x := by
  simp only [floatNeg, realValue, Int.cast_neg, neg_mul]

theorem roundBits_neg_stored (b : ℕ) (hb : 2 ≤ b) (x : BinaryFloat)
    (hx : fitsPrecision b x) :
    realValue (roundBits b (-realValue x)) = -realValue x := by
  rw [← floatNeg_value]
  exact roundBits_exact_representable b hb (floatNeg x) (floatNeg_fits b x hx)

theorem roundBits_neg_rounded (b : ℕ) (hb : 2 ≤ b) (x : ℝ) :
    realValue (roundBits b (-realValue (roundBits b x))) = -realValue (roundBits b x) :=
  roundBits_neg_stored b hb (roundBits b x) (roundBits_correct b hb x).1

end SchurFormal
