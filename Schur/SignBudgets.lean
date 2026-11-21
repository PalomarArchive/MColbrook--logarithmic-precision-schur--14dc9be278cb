module

public import Schur.LocalErrors
public import Schur.ScalarCount
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! The two sign-iteration rows of the manuscript's precision table imply
the actual local-error and accumulated-error bounds with the fixed constants.
The analytic uniform-iterate theorem and the QR inverse kernel remain separate
obligations. They are not hypotheses disguised as conclusions here. -/

public section

namespace SchurFormal

theorem signStabilityBudget (N : ℕ) (q K B : ℝ)
    (hK : 0 < K) (hB : 0 < B)
    (hq : q ≤ 1 / ((2 : ℝ) ^ 31 * ((N : ℝ) + 1) * K ^ 8 * B ^ 16)) :
    q * (K * B) ^ 3 ≤
      (1 / (4 * K * B)) / (4 * ((N : ℝ) + 1) * (4096 * K ^ 2 * B ^ 6) ^ 2) := by
  have hmul := (le_div_iff₀ (by positivity :
    0 < (2 : ℝ) ^ 31 * ((N : ℝ) + 1) * K ^ 8 * B ^ 16)).mp hq
  rw [div_div]
  apply (le_div_iff₀ (by positivity :
    0 < 4 * K * B * (4 * ((N : ℝ) + 1) * (4096 * K ^ 2 * B ^ 6) ^ 2))).mpr
  calc
    _ = (1 / 8 : ℝ) *
        (q * ((2 : ℝ) ^ 31 * ((N : ℝ) + 1) * K ^ 8 * B ^ 16)) := by
      norm_num
      ring
    _ ≤ (1 / 8 : ℝ) * 1 := mul_le_mul_of_nonneg_left hmul (by norm_num)
    _ ≤ 1 := by norm_num

theorem signAccuracyBudget (N : ℕ) (q K B τ : ℝ)
    (hK : 0 < K) (hB : 0 < B)
    (hq : q ≤ τ / ((2 : ℝ) ^ 16 * ((N : ℝ) + 1) * K ^ 5 * B ^ 9)) :
    ((N : ℝ) + 1) * (4096 * K ^ 2 * B ^ 6) * (q * (K * B) ^ 3) ≤ τ / 16 := by
  have hmul := (le_div_iff₀ (by positivity :
    0 < (2 : ℝ) ^ 16 * ((N : ℝ) + 1) * K ^ 5 * B ^ 9)).mp hq
  calc
    _ = (1 / 16 : ℝ) *
      (q * ((2 : ℝ) ^ 16 * ((N : ℝ) + 1) * K ^ 5 * B ^ 9)) := by
        norm_num
        ring
    _ ≤ (1 / 16 : ℝ) * τ := mul_le_mul_of_nonneg_left hmul (by norm_num)
    _ = τ / 16 := by ring

theorem inverseSmallnessBudget (q K B : ℝ) (hK : 0 < K) (hB : 0 < B)
    (hq : q ≤ 1 / (16 * (K * B) ^ 2)) :
    q * ((2 * K * B) * (2 * K * B)) ≤ 1 / 4 := by
  have hmul := (le_div_iff₀ (by positivity : 0 < 16 * (K * B) ^ 2)).mp hq
  nlinarith [hmul]

theorem signRadius_le_one (K B : ℝ) (hK : 1 ≤ K) (hB : 1 ≤ B) :
    1 / (4 * K * B) ≤ 1 := by
  have hKB : 1 ≤ K * B := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hK) (sub_nonneg.mpr hB)]
  apply (div_le_iff₀ (by positivity : 0 < 4 * K * B)).mpr
  nlinarith

theorem signLipschitz_ge_one (K B : ℝ) (hK : 1 ≤ K) (hB : 1 ≤ B) :
    1 ≤ 4096 * K ^ 2 * B ^ 6 := by
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have hB6 : 1 ≤ B ^ 6 := one_le_pow₀ hB
  have hprod : 1 ≤ K ^ 2 * B ^ 6 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hK2) (sub_nonneg.mpr hB6)]
  nlinarith

theorem precisionCeiling_sufficient (A allowance : ℝ) (hA : 0 < A)
    (hallowance : 0 < allowance) (b : ℕ)
    (hb : Nat.ceil (Real.log (A / allowance) / Real.log 2) ≤ b) :
    A * (2 : ℝ) ^ (-(b : ℤ)) ≤ allowance := by
  have hpow : A / allowance ≤ (2 : ℝ) ^ b :=
    (log2Ceil_power_bound (A / allowance) (div_pos hA hallowance)).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hb)
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ b)).mpr
  have h := (div_le_iff₀ hallowance).mp hpow
  nlinarith

end SchurFormal
