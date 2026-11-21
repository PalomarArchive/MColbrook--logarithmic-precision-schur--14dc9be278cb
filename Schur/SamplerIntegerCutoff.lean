module

public import Schur.SamplerCutoffs
public import Schur.SamplerWordEntry

/-! The dyadic radial cutoff is exactly a pair of native word comparisons.
This permits the finite program to guard before any logarithm evaluation. -/

public section
namespace SchurFormal

theorem samplerCutoff_power_identity (m ell : ℕ) (hle : ell ≤ m) :
    2 * dyadicValue ell * (2 : ℝ) ^ m = (2 : ℝ) ^ (m - ell + 1) := by
  have hp : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - ell) * (2 : ℝ) ^ ell := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hp, dyadicValue, zpow_neg, zpow_natCast, pow_succ]
  field_simp

theorem samplerEndpoint_lower_cutoff_iff (m ell j : ℕ) (hle : ell ≤ m) :
    2 * dyadicValue ell ≤ samplerEndpoint m j ↔ 2 ^ (m - ell + 1) ≤ j := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rw [samplerEndpoint, le_div_iff₀ hp, samplerCutoff_power_identity m ell hle]
  exact_mod_cast (Iff.rfl : 2 ^ (m - ell + 1) ≤ j ↔ 2 ^ (m - ell + 1) ≤ j)

theorem samplerEndpoint_upper_cutoff_iff (m ell j : ℕ) (hell : 1 ≤ ell) (hle : ell ≤ m) :
    samplerEndpoint m j ≤ 1 - 2 * dyadicValue ell ↔
      j ≤ 2 ^ m - 2 ^ (m - ell + 1) := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hpower : 2 ^ (m - ell + 1) ≤ (2 : ℕ) ^ m :=
    pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)
  have hcast : ((2 ^ m - 2 ^ (m - ell + 1) : ℕ) : ℝ) =
      (2 : ℝ) ^ m - (2 : ℝ) ^ (m - ell + 1) := by
    rw [Nat.cast_sub hpower]
    norm_cast
  have hid : (1 - 2 * dyadicValue ell) * (2 : ℝ) ^ m =
      ((2 ^ m - 2 ^ (m - ell + 1) : ℕ) : ℝ) := by
    rw [hcast, sub_mul, one_mul, samplerCutoff_power_identity m ell hle]
  rw [samplerEndpoint, div_le_iff₀ hp, hid]
  exact_mod_cast (Iff.rfl :
    j ≤ 2 ^ m - 2 ^ (m - ell + 1) ↔ j ≤ 2 ^ m - 2 ^ (m - ell + 1))

end SchurFormal
