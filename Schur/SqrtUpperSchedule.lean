module

public import Schur.IntegerSelectors

public section
namespace SchurFormal.ExplicitSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def sqrtUpper64 (n : ℕ) : ℝ :=
  (SelectorVM.ceilingSqrt (n * (2 ^ 128)) : ℝ) / (2 : ℝ) ^ 64

theorem sqrtUpper64_eq_ceiling (n : ℕ) :
    sqrtUpper64 n =
      (Nat.ceil (Real.sqrt (n : ℝ) * (2 : ℝ) ^ 64) : ℝ) / (2 : ℝ) ^ 64 := by
  have hs : Real.sqrt ((n * (2 ^ 128) : ℕ) : ℝ) = Real.sqrt (n : ℝ) * (2 : ℝ) ^ 64 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Real.sqrt_mul (Nat.cast_nonneg n)]
    have hp : (2 : ℝ) ^ 128 = ((2 : ℝ) ^ 64) ^ 2 := by rw [← pow_mul]
    rw [hp, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
  rw [sqrtUpper64, SelectorVM.ceilingSqrt_eq_realCeil, hs]

theorem sqrtUpper64_lower (n : ℕ) : Real.sqrt (n : ℝ) ≤ sqrtUpper64 n := by
  rw [sqrtUpper64_eq_ceiling]
  apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ 64)).mpr
  exact Nat.le_ceil _

theorem sqrtUpper64_upper (n : ℕ) (hn : 0 < n) :
    sqrtUpper64 n ≤ 2 * Real.sqrt (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt hn1
  have hscale : (1 : ℝ) ≤ (2 : ℝ) ^ 64 := one_le_pow₀ (by norm_num)
  have hproduct : (1 : ℝ) ≤ Real.sqrt (n : ℝ) * (2 : ℝ) ^ 64 := by
    simpa only [one_mul] using mul_le_mul hsqrt hscale (by norm_num : (0 : ℝ) ≤ 1)
      (Real.sqrt_nonneg _)
  have hc := Nat.ceil_lt_add_one
    (show 0 ≤ Real.sqrt (n : ℝ) * (2 : ℝ) ^ 64 by positivity)
  rw [sqrtUpper64_eq_ceiling]
  apply (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ 64)).mpr
  nlinarith

theorem sqrtUpper64_positive (n : ℕ) (hn : 0 < n) : 0 < sqrtUpper64 n :=
  (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).trans_le (sqrtUpper64_lower n)

theorem sqrtUpper64_numerator_bound (n : ℕ) (hn : 0 < n) :
    SelectorVM.ceilingSqrt (n * (2 ^ 128)) ≤ (2 ^ 65) * n := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : Real.sqrt (n : ℝ) ≤ n := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨Nat.cast_nonneg n, ?_⟩
    have h := mul_le_mul_of_nonneg_left hnR (Nat.cast_nonneg n)
    nlinarith
  have hsig : sqrtUpper64 n ≤ 2 * (n : ℝ) :=
    (sqrtUpper64_upper n hn).trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  have hc : (SelectorVM.ceilingSqrt (n * (2 ^ 128)) : ℝ) ≤
      (2 : ℝ) ^ 65 * (n : ℝ) := by
    have h := (div_le_iff₀ (by positivity : 0 < (2 : ℝ) ^ 64)).mp hsig
    calc
      _ ≤ 2 * (n : ℝ) * (2 : ℝ) ^ 64 := h
      _ = (2 : ℝ) ^ 65 * (n : ℝ) := by ring
  exact_mod_cast hc

end SchurFormal.ExplicitSchedule
