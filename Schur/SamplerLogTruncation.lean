module

public import Schur.HouseholderNorm
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic

/-! Analytic error of the sampler's range-reduced logarithm series.
The imported quantitative remainder is Mathlib's proved real logarithm
estimate, not an assumption on the floating-point evaluation. -/

public section

namespace SchurFormal

open Finset

@[expose] noncomputable def samplerLogSeries (J : ℕ) (v : ℝ) : ℝ :=
  2 * ∑ j ∈ range J, ((v - 1) / (v + 1)) ^ (2 * j + 1) / (2 * j + 1)

theorem samplerLog_reduced_argument (v : ℝ) (hv : 1 ≤ v) (hv2 : v ≤ 2) :
    0 ≤ (v - 1) / (v + 1) ∧ (v - 1) / (v + 1) ≤ 1 / 3 := by
  have hp : 0 < v + 1 := by linarith
  constructor
  · exact div_nonneg (by linarith) hp.le
  · apply (div_le_iff₀ hp).mpr
    linarith

theorem samplerLog_argument_identity (v : ℝ) (hv : 1 ≤ v) :
    (1 + (v - 1) / (v + 1)) / (1 - (v - 1) / (v + 1)) = v := by
  have hp : v + 1 ≠ 0 := by linarith
  have hm : 1 - (v - 1) / (v + 1) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    have hh : v - 1 = v + 1 := (div_eq_one_iff_eq hp).mp he.symm
    linarith
  field_simp
  <;> ring

theorem samplerLog_geometric_tail (J : ℕ) (w : ℝ)
    (hw : 0 ≤ w) (hw3 : w ≤ 1 / 3) :
    2 * w ^ (2 * J + 1) / (1 - w ^ 2) ≤ (1 / 9 : ℝ) ^ J := by
  have hs : w ^ 2 ≤ (1 / 9 : ℝ) := by nlinarith
  have hd : 0 < 1 - w ^ 2 := by linarith
  apply (div_le_iff₀ hd).mpr
  have hp : (w ^ 2) ^ J ≤ (1 / 9 : ℝ) ^ J :=
    pow_le_pow_left₀ (sq_nonneg w) hs J
  rw [pow_add, pow_one, pow_mul]
  have hb : (2 : ℝ) * w ≤ 1 - w ^ 2 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hb (pow_nonneg (sq_nonneg w) J)
  have hmul2 := mul_le_mul_of_nonneg_right hp hd.le
  nlinarith

theorem samplerLogSeries_error (J : ℕ) (v : ℝ) (hv : 1 ≤ v) (hv2 : v ≤ 2) :
    |samplerLogSeries J v - Real.log v| ≤ (1 / 9 : ℝ) ^ J := by
  let w := (v - 1) / (v + 1)
  obtain ⟨hw, hw3⟩ := samplerLog_reduced_argument v hv hv2
  have hw1 : |w| < 1 := by dsimp [w]; rw [abs_of_nonneg hw]; linarith
  have ht := Real.sum_range_sub_log_div_le hw1 J
  rw [samplerLog_argument_identity v hv, abs_of_nonneg hw] at ht
  have habs : |samplerLogSeries J v - Real.log v| =
      2 * |1 / 2 * Real.log v - ∑ j ∈ range J, w ^ (2 * j + 1) / (2 * j + 1)| := by
    calc
      _ = |2 * (1 / 2 * Real.log v - ∑ j ∈ range J, w ^ (2 * j + 1) / (2 * j + 1))| := by
        rw [abs_sub_comm]
        congr 1
        dsimp [samplerLogSeries, w]
        ring
      _ = _ := by rw [abs_mul]; norm_num
  rw [habs]
  calc
    _ ≤ 2 * (w ^ (2 * J + 1) / (1 - w ^ 2)) := mul_le_mul_of_nonneg_left ht (by norm_num)
    _ = 2 * w ^ (2 * J + 1) / (1 - w ^ 2) := by ring
    _ ≤ (1 / 9 : ℝ) ^ J := samplerLog_geometric_tail J w hw hw3

theorem samplerLogSeries_error_dyadic (J : ℕ) (v : ℝ) (hv : 1 ≤ v) (hv2 : v ≤ 2) :
    |samplerLogSeries J v - Real.log v| ≤ (2 : ℝ) ^ (-(J : ℤ)) := by
  have ht := samplerLogSeries_error J v hv hv2
  have hp : (1 / 9 : ℝ) ^ J ≤ (1 / 2 : ℝ) ^ J :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) J
  have he : (1 / 2 : ℝ) ^ J = (2 : ℝ) ^ (-(J : ℤ)) := by
    rw [zpow_neg, zpow_natCast]
    simp [one_div, inv_pow]
  exact ht.trans (he ▸ hp)

end SchurFormal
