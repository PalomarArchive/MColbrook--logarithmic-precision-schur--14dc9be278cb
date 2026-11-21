module

public import Schur.SamplerLogTruncation
public import Mathlib.Analysis.SpecialFunctions.Complex.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Tactic

/-! Explicit analytic tails for the finite arctangent and Machin series
used by the sampler. The infinite series and Machin identity are imported
from Mathlib with their actual hypotheses. -/

public section

namespace SchurFormal

open Finset

@[expose] noncomputable def samplerArctanSeries (J : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range J, (-1) ^ j * x ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ)

@[expose] noncomputable def samplerMachinSeries (J : ℕ) : ℝ :=
  16 * samplerArctanSeries J (1 / 5) - 4 * samplerArctanSeries J (1 / 239)

theorem samplerSeries_geometric_remainder (f : ℕ → ℝ) (L C t : ℝ)
    (hf : HasSum f L) (ht : 0 ≤ t) (ht1 : t < 1) (J : ℕ)
    (hterm : ∀ k, ‖f (k + J)‖ ≤ C * t ^ k) :
    |L - ∑ j ∈ range J, f j| ≤ C / (1 - t) := by
  have hsum := hf.summable.sum_add_tsum_nat_add J
  rw [hf.tsum_eq] at hsum
  have hid : L - ∑ j ∈ range J, f j = ∑' k, f (k + J) := by linarith
  rw [hid, ← Real.norm_eq_abs]
  simpa only [div_eq_mul_inv] using
    tsum_of_norm_bounded ((hasSum_geometric_of_lt_one ht ht1).mul_left C) hterm

theorem samplerArctanSeries_remainder (J : ℕ) (x : ℝ) (hx : |x| < 1) :
    |samplerArctanSeries J x - Real.arctan x| ≤
      |x| ^ (2 * J + 1) / (1 - |x| ^ 2) := by
  have ht : |x| ^ 2 < 1 := by nlinarith [abs_nonneg x]
  have hf := Real.hasSum_arctan (by simpa only [Real.norm_eq_abs] using hx)
  have h := samplerSeries_geometric_remainder _ _ (|x| ^ (2 * J + 1)) (|x| ^ 2)
    hf (sq_nonneg _) ht J (fun k => by
      have hd : (1 : ℝ) ≤ ((2 * (k + J) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ 2 * (k + J) + 1)
      calc
        ‖(-1 : ℝ) ^ (k + J) * x ^ (2 * (k + J) + 1) /
            ((2 * (k + J) + 1 : ℕ) : ℝ)‖ =
            |x| ^ (2 * (k + J) + 1) / ((2 * (k + J) + 1 : ℕ) : ℝ) := by
          simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
            one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity :
              (0 : ℝ) ≤ ((2 * (k + J) + 1 : ℕ) : ℝ))]
        _ ≤ |x| ^ (2 * (k + J) + 1) / 1 := by gcongr
        _ = |x| ^ (2 * J + 1) * (|x| ^ 2) ^ k := by
          rw [div_one, ← pow_mul, ← pow_add]
          congr 1
          omega)
  simpa only [samplerArctanSeries, abs_sub_comm] using h

theorem samplerArctan_geometric_tail (J : ℕ) (x : ℝ) (hx : |x| ≤ 1 / 5) :
    |x| ^ (2 * J + 1) / (1 - |x| ^ 2) ≤ (1 / 25 : ℝ) ^ J := by
  have hs : |x| ^ 2 ≤ (1 / 25 : ℝ) := by nlinarith [abs_nonneg x]
  have hd : 0 < 1 - |x| ^ 2 := by linarith
  apply (div_le_iff₀ hd).mpr
  have hp : (|x| ^ 2) ^ J ≤ (1 / 25 : ℝ) ^ J :=
    pow_le_pow_left₀ (sq_nonneg _) hs J
  rw [pow_add, pow_one, pow_mul]
  have hb : |x| ≤ 1 - |x| ^ 2 := by nlinarith [abs_nonneg x]
  have hmul := mul_le_mul_of_nonneg_right hb (pow_nonneg (sq_nonneg |x|) J)
  have hmul2 := mul_le_mul_of_nonneg_right hp hd.le
  nlinarith

theorem samplerArctanSeries_error (J : ℕ) (x : ℝ) (hx : |x| ≤ 1 / 5) :
    |samplerArctanSeries J x - Real.arctan x| ≤ (1 / 25 : ℝ) ^ J :=
  (samplerArctanSeries_remainder J x (by linarith)).trans
    (samplerArctan_geometric_tail J x hx)

theorem samplerMachinSeries_remainder (J : ℕ) :
    |samplerMachinSeries J - Real.pi| ≤ 20 * (1 / 25 : ℝ) ^ J := by
  have hpi : Real.pi = 16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239) := by
    have h := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
    norm_num only [inv_eq_one_div] at h
    linarith
  have h5 := samplerArctanSeries_error J (1 / 5) (by norm_num)
  have h239 := samplerArctanSeries_error J (1 / 239) (by norm_num)
  rw [samplerMachinSeries, hpi]
  have hid : 16 * samplerArctanSeries J (1 / 5) - 4 * samplerArctanSeries J (1 / 239) -
      (16 * Real.arctan (1 / 5) - 4 * Real.arctan (1 / 239)) =
      16 * (samplerArctanSeries J (1 / 5) - Real.arctan (1 / 5)) -
        4 * (samplerArctanSeries J (1 / 239) - Real.arctan (1 / 239)) := by ring
  rw [hid]
  have ht := abs_sub (16 * (samplerArctanSeries J (1 / 5) - Real.arctan (1 / 5)))
    (4 * (samplerArctanSeries J (1 / 239) - Real.arctan (1 / 239)))
  rw [abs_mul, abs_mul] at ht
  norm_num at ht
  linarith

end SchurFormal
