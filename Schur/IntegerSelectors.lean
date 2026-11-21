module

public import Schur.SelectorExecution

public section
namespace SchurFormal.SelectorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem dyadicRootDown_inverse_up (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1) (k : ℕ) :
    dyadicRootDown x k = (dyadicRootUp x⁻¹ k)⁻¹ := by
  have hlog : Real.logb 2 x ≤ 0 := by
    rw [Real.logb]
    exact div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hx.le hx1)
      (Real.log_nonneg (by norm_num))
  have ha : Real.logb 2 x / (k : ℝ) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hlog (Nat.cast_nonneg k)
  have hc : ((Nat.ceil (-(Real.logb 2 x / (k : ℝ))) : ℕ) : ℤ) =
      Int.ceil (-(Real.logb 2 x / (k : ℝ))) :=
    Int.natCast_ceil_eq_ceil (neg_nonneg.mpr ha)
  unfold dyadicRootDown dyadicRootUp
  rw [Real.logb_inv, neg_div, ← zpow_natCast, ← zpow_neg, hc, Int.ceil_neg, neg_neg]

theorem rationalDown_value (u v k : ℕ) (hu : 0 < u) (hv : 0 < v) (huv : u ≤ v) :
    (2 : ℝ) ^ (-(rationalRootExponent v u k : ℤ)) =
      dyadicRootDown ((u : ℝ) / v) k := by
  have huR : 0 < (u : ℝ) := Nat.cast_pos.mpr hu
  have hvR : 0 < (v : ℝ) := Nat.cast_pos.mpr hv
  have hx : (u : ℝ) / v ≤ 1 := by
    rw [div_le_one hvR]
    exact_mod_cast huv
  rw [dyadicRootDown_inverse_up _ (div_pos huR hvR) hx, inv_div,
    ← rationalRootExponent_value, zpow_neg, zpow_natCast]

@[expose] def ceilingSqrt (n : ℕ) : ℕ :=
  if n.sqrt * n.sqrt = n then n.sqrt else n.sqrt + 1

theorem ceilingSqrt_square (n : ℕ) : n ≤ ceilingSqrt n * ceilingSqrt n := by
  unfold ceilingSqrt
  split_ifs with h
  · omega
  · exact (Nat.lt_succ_sqrt n).le

theorem ceilingSqrt_before (n j : ℕ) (hj : j < ceilingSqrt n) : j * j < n := by
  unfold ceilingSqrt at hj
  split_ifs at hj with h
  · have hj' : j + 1 ≤ n.sqrt := by omega
    have hs := Nat.sqrt_le n
    nlinarith
  · have hj' : j ≤ n.sqrt := by omega
    have hs := Nat.mul_le_mul hj' hj'
    have hn := Nat.sqrt_le n
    omega

theorem ceilingSqrt_le_iff (n j : ℕ) : ceilingSqrt n ≤ j ↔ n ≤ j * j := by
  constructor
  · intro h
    exact (ceilingSqrt_square n).trans (Nat.mul_le_mul h h)
  · intro h
    by_contra hnot
    have hbefore := ceilingSqrt_before n j (lt_of_not_ge hnot)
    omega

theorem ceilingSqrt_eq_realCeil (n : ℕ) :
    ceilingSqrt n = Nat.ceil (Real.sqrt (n : ℝ)) := by
  apply le_antisymm
  · apply (ceilingSqrt_le_iff n _).mpr
    have h := Nat.le_ceil (Real.sqrt (n : ℝ))
    have hs := (Real.sqrt_le_iff.mp h).2
    rw [pow_two] at hs
    exact_mod_cast hs
  · apply Nat.ceil_le.mpr
    apply Real.sqrt_le_iff.mpr
    refine ⟨Nat.cast_nonneg _, ?_⟩
    rw [pow_two]
    exact_mod_cast ceilingSqrt_square n

end SchurFormal.SelectorVM
