module

public import Schur.ComplexRounding
public import Mathlib.Tactic

public section

namespace SchurFormal

/-- The manuscript's fixed constant implies all local QR smallness
conditions used by the scalar and reflector lemmas. -/
theorem qrKernel_smallness (m : ℕ) (hm : 1 ≤ m) (u : ℝ) (hu : 0 ≤ u)
    (hkernel : (2 : ℝ) ^ 20 * (m : ℝ) ^ 6 * u ≤ 1 / 4) :
    (m : ℝ) * u ≤ 1 / 4194304 := by
  have hmreal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpow : (m : ℝ) ≤ (m : ℝ) ^ 6 := by
    simpa using pow_le_pow_right₀ hmreal (by decide : 1 ≤ 6)
  have hweighted := mul_le_mul_of_nonneg_right hpow hu
  norm_num only [pow_succ, pow_zero, one_mul] at hkernel
  nlinarith [hkernel, hweighted]

theorem qrKernel_roundingUnit_small (b m : ℕ) (hm : 1 ≤ m)
    (hkernel : (2 : ℝ) ^ 20 * (m : ℝ) ^ 6 * roundingUnit b ≤ 1 / 4) :
    (m : ℝ) * roundingUnit b ≤ 1 / 1024 := by
  exact (qrKernel_smallness m hm (roundingUnit b) (roundingUnit_pos b).le hkernel).trans
    (by norm_num)

theorem qrKernel_scalar_small (b m : ℕ) (hm : 1 ≤ m)
    (hkernel : (2 : ℝ) ^ 20 * (m : ℝ) ^ 6 * roundingUnit b ≤ 1 / 4) :
    roundingUnit b ≤ 1 / 4194304 := by
  have hmreal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hu := (roundingUnit_pos b).le
  have hweighted := mul_le_mul_of_nonneg_right hmreal hu
  simpa only [one_mul] using hweighted.trans
    (qrKernel_smallness m hm (roundingUnit b) hu hkernel)

end SchurFormal
