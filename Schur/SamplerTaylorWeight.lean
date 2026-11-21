module

public import Schur.SamplerTrigTruncation
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic

/-! The absolute term sum used in the sampler's rounding ledger.
The hyperbolic series and exponential bound are proved Mathlib results. -/

public section

namespace SchurFormal

@[expose] noncomputable def samplerTaylorWeight (x : ℝ) (offset J : ℕ) : ℝ :=
  ∑ j : Fin J, samplerTaylorMagnitude x offset j.val

theorem samplerTaylorWeight_nonneg (x : ℝ) (offset J : ℕ) :
    0 ≤ samplerTaylorWeight x offset J :=
  Finset.sum_nonneg (fun _ _ => samplerTaylorMagnitude_nonneg _ _ _)

theorem samplerExpSeven_bound : Real.exp 7 ≤ (2048 : ℝ) := by
  have h1 : Real.exp 1 ≤ (11 / 4 : ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
  calc
    _ = Real.exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (11 / 4 : ℝ) ^ 7 := pow_le_pow_left₀ (Real.exp_pos 1).le h1 7
    _ ≤ _ := by norm_num

theorem samplerTaylorWeight_le_exp (x : ℝ) (offset J : ℕ) (ho : offset ≤ 1) :
    samplerTaylorWeight x offset J ≤ Real.exp |x| := by
  have hpos := Real.exp_pos (-|x|)
  have horder : Real.exp (-|x|) ≤ Real.exp |x| :=
    Real.exp_le_exp.mpr (by linarith [abs_nonneg x])
  unfold samplerTaylorWeight
  rw [Fin.sum_univ_eq_sum_range]
  interval_cases offset
  · have hs := sum_le_hasSum (Finset.range J) (fun j hj => by positivity)
      (Real.hasSum_cosh |x|)
    have hb : Real.cosh |x| ≤ Real.exp |x| := by rw [Real.cosh_eq]; linarith
    simpa only [samplerTaylorMagnitude, Nat.add_zero] using hs.trans hb
  · have hs := sum_le_hasSum (Finset.range J) (fun j hj => by positivity)
      (Real.hasSum_sinh |x|)
    have hb : Real.sinh |x| ≤ Real.exp |x| := by rw [Real.sinh_eq]; linarith
    simpa only [samplerTaylorMagnitude] using hs.trans hb

theorem samplerTaylorWeight_bound (x : ℝ) (hx : |x| ≤ 7) (offset J : ℕ)
    (ho : offset ≤ 1) : samplerTaylorWeight x offset J ≤ (2048 : ℝ) := by
  exact (samplerTaylorWeight_le_exp x offset J ho).trans
    ((Real.exp_le_exp.mpr hx).trans samplerExpSeven_bound)

end SchurFormal
