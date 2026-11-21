module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Numeric compatibility of constants used in the Schur estimates

These lemmas verify arithmetic coefficients. Their premises do not assert
matrix-error estimates, and their conclusions do not prove those estimates.
-/

public section

namespace SchurFormal

theorem kernelConstant_ge_two : (2 : ℝ) ≤ 2 ^ 20 := by
  norm_num

theorem kernelProduct_ge_four
    (K B : ℝ) (hK : 2 ≤ K) (hB : 2 ≤ B) : 4 ≤ K * B := by
  calc
    4 = (2 : ℝ) * 2 := by norm_num
    _ ≤ K * B := mul_le_mul hK hB (by norm_num) (by linarith)

theorem dimension_cube_le_sixth (m : ℝ) (hm : 1 ≤ m) : m ^ 3 ≤ m ^ 6 := by
  have hm0 : 0 ≤ m := by linarith
  have hm3 : 1 ≤ m ^ 3 := by
    have h := mul_nonneg (sub_nonneg.mpr hm)
      (show 0 ≤ m ^ 2 + m + 1 by positivity)
    nlinarith [h]
  nlinarith [sq_nonneg (m ^ 3 - 1)]

/-- The concrete inverse coefficient fits in three quarters of the common budget.

Here `x` stands for `KB`; the factor `(2*x)*(2*x)^2` is the stated norm product.
This theorem proves coefficient arithmetic only.
-/
theorem inverseLedger_le_threeQuarters
    (m u x : ℝ) (hm : 1 ≤ m) (hu : 0 ≤ u) (hx : 0 ≤ x) :
    (3 * (2 : ℝ) ^ 15) * m ^ 3 * u * ((2 * x) * (2 * x) ^ 2) ≤
      (3 / 4 : ℝ) * ((2 : ℝ) ^ 20 * m ^ 6 * u) * x ^ 3 := by
  have hdim := dimension_cube_le_sixth m hm
  calc
    (3 * (2 : ℝ) ^ 15) * m ^ 3 * u * ((2 * x) * (2 * x) ^ 2) =
        (3 * (2 : ℝ) ^ 18 * u * x ^ 3) * m ^ 3 := by ring
    _ ≤ (3 * (2 : ℝ) ^ 18 * u * x ^ 3) * m ^ 6 :=
      mul_le_mul_of_nonneg_left hdim (by positivity)
    _ = (3 / 4 : ℝ) * ((2 : ℝ) ^ 20 * m ^ 6 * u) * x ^ 3 := by ring

/-- Halving the inverse error and adding the elementary addition allowance. -/
theorem halfNewtonCoefficient_le
    (q x : ℝ) (hq : 0 ≤ q) (hx : 4 ≤ x) :
    (3 / 8 : ℝ) * q * x ^ 3 + 3 * q * x ≤ (9 / 16 : ℝ) * q * x ^ 3 := by
  have hx0 : 0 ≤ x := by linarith
  have hsquare : 16 ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 4)]
  have hcube : 16 * x ≤ x ^ 3 := by
    have h := mul_nonneg (sub_nonneg.mpr hsquare) hx0
    nlinarith [h]
  have hmul := mul_le_mul_of_nonneg_left hcube hq
  nlinarith [hmul]

/-- The printed inverse coefficient and addition allowance fit strictly below one budget
as coefficients, for every dimension at least one and `KB>=4`.

The resulting error inequality is non-strict because `u` may be zero.
-/
theorem halfNewtonLedger_le
    (m u x : ℝ) (hm : 1 ≤ m) (hu : 0 ≤ u) (hx : 4 ≤ x) :
    (1 / 2 : ℝ) * ((3 * (2 : ℝ) ^ 15) * m ^ 3 * u *
        ((2 * x) * (2 * x) ^ 2)) + 3 * ((2 : ℝ) ^ 20 * m ^ 6 * u) * x ≤
      ((2 : ℝ) ^ 20 * m ^ 6 * u) * x ^ 3 := by
  have hx0 : 0 ≤ x := by linarith
  have hq : 0 ≤ (2 : ℝ) ^ 20 * m ^ 6 * u := by positivity
  have hinv := inverseLedger_le_threeQuarters m u x hm hu hx0
  have hhalf := mul_le_mul_of_nonneg_left hinv (by norm_num : 0 ≤ (1 / 2 : ℝ))
  have hcoeff := halfNewtonCoefficient_le ((2 : ℝ) ^ 20 * m ^ 6 * u) x hq hx
  have hnonneg : 0 ≤ ((2 : ℝ) ^ 20 * m ^ 6 * u) * x ^ 3 := by positivity
  nlinarith [hhalf, hcoeff, hnonneg]

theorem contourCoefficient_eq :
    ((24 : ℝ) / (2 * Real.pi)) * 32 * 4 ^ 2 = 6144 / Real.pi := by
  field_simp [Real.pi_ne_zero]
  <;> ring

theorem contourCoefficient_lt : (6144 : ℝ) / Real.pi < 4096 := by
  apply (div_lt_iff₀ Real.pi_pos).2
  nlinarith [Real.pi_gt_three]

end SchurFormal
