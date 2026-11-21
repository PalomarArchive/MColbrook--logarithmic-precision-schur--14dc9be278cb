module

public import Schur.SamplerPrecisionBudget
public import Schur.ExactRepresentation
public import Mathlib.Tactic

/-! Integer coefficient exactness follows from the actual sampler precision.
Uniform exactness still requires the separate b≥mU interface. -/

public section
namespace SchurFormal

theorem samplerPrecision_power_bound (b J : ℕ)
    (hscaled : roundingUnit b * ((J : ℝ) + 1) ^ 2 ≤ 1 / (2 : ℝ) ^ 60) :
    (2 : ℝ) ^ 60 * ((J : ℝ) + 1) ^ 2 ≤ (2 : ℝ) ^ b := by
  have hs : ((J : ℝ) + 1) ^ 2 / (2 : ℝ) ^ b ≤ 1 / (2 : ℝ) ^ 60 := by
    simpa only [roundingUnit, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm] using hscaled
  have h := (div_le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ b)
    (by positivity : (0 : ℝ) < (2 : ℝ) ^ 60)).mp hs
  nlinarith

theorem samplerSeriesInteger_exact (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (z : ℤ)
    (hscaled : roundingUnit b * ((J : ℝ) + 1) ^ 2 ≤ 1 / (2 : ℝ) ^ 60)
    (hz : |(z : ℝ)| ≤ 4 * ((J : ℝ) + 1) ^ 2) :
    realValue (roundBits b (z : ℝ)) = (z : ℝ) := by
  have hpow := samplerPrecision_power_bound b J hscaled
  have hS : 1 ≤ ((J : ℝ) + 1) ^ 2 := by nlinarith [show (0 : ℝ) ≤ J by positivity]
  have hreal : |(z : ℝ)| < (2 : ℝ) ^ b := by
    norm_num at hpow
    nlinarith
  have hInt : |z| < (2 : ℤ) ^ b := by exact_mod_cast hreal
  have hAbs : (z.natAbs : ℤ) < (2 : ℤ) ^ b := by
    simpa only [Int.natCast_natAbs] using hInt
  have hfit : z.natAbs < 2 ^ b := by exact_mod_cast hAbs
  exact roundBits_exact_integer b hb z hfit

theorem samplerSeriesProduct_exact (b : ℕ) (hb : 2 ≤ b) (J a c : ℕ)
    (hscaled : roundingUnit b * ((J : ℝ) + 1) ^ 2 ≤ 1 / (2 : ℝ) ^ 60)
    (ha : a ≤ 2 * J + 2) (hc : c ≤ 2 * J + 2) :
    realValue (roundBits b ((a * c : ℕ) : ℝ)) = ((a * c : ℕ) : ℝ) := by
  have haR : (a : ℝ) ≤ 2 * (J : ℝ) + 2 := by exact_mod_cast ha
  have hcR : (c : ℝ) ≤ 2 * (J : ℝ) + 2 := by exact_mod_cast hc
  have hmul := mul_le_mul haR hcR (by positivity : (0 : ℝ) ≤ c) (by positivity : (0 : ℝ) ≤ 2 * J + 2)
  have hz : |(((a * c : ℕ) : ℤ) : ℝ)| ≤ 4 * ((J : ℝ) + 1) ^ 2 := by
    push_cast
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ (a : ℝ) * c)]
    nlinarith
  simpa only [Int.cast_natCast] using samplerSeriesInteger_exact b hb J (a * c : ℕ) hscaled hz

end SchurFormal
