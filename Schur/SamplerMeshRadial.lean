module

public import Schur.SamplerRadialDomain
public import Schur.SamplerPolarProduct
public import Schur.GaussianBoxMuller
public import Mathlib.Tactic

/-! Pointwise radial logarithm and square-root estimates for mesh coupling. -/

public section
namespace SchurFormal

theorem samplerRadialLog_interval (ell : ℕ) (x : ℝ)
    (hlo : dyadicValue ell ≤ x) (hhi : x ≤ 1 - dyadicValue ell) :
    dyadicValue ell ≤ -Real.log x ∧ -Real.log x ≤ (ell : ℝ) := by
  have ha : 0 < dyadicValue ell := by unfold dyadicValue; positivity
  have hx : 0 < x := ha.trans_le hlo
  have hl := Real.log_le_sub_one_of_pos hx
  have hlow : dyadicValue ell ≤ -Real.log x := by linarith
  have hmon := Real.log_le_log ha hlo
  have hloga : Real.log (dyadicValue ell) = -(ell : ℝ) * Real.log 2 := by
    rw [dyadicValue, Real.log_zpow]
    simp
  have h2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hw := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ ell by positivity)
  exact ⟨hlow, by nlinarith⟩

theorem samplerLog_mesh (a u v Δ : ℝ) (ha : 0 < a) (hv : a ≤ v)
    (hvu : v ≤ u) (hΔ : u - v ≤ Δ) :
    |Real.log u - Real.log v| ≤ Δ / a := by
  have hv0 : 0 < v := ha.trans_le hv
  have hu0 : 0 < u := hv0.trans_le hvu
  have hmon := Real.log_le_log hv0 hvu
  have hlog := Real.log_le_sub_one_of_pos (div_pos hu0 hv0)
  have he : Real.log u - Real.log v = Real.log (u / v) :=
    (Real.log_div hu0.ne' hv0.ne').symm
  rw [abs_of_nonneg (sub_nonneg.mpr hmon), he]
  calc
    _ ≤ u / v - 1 := hlog
    _ = (u - v) / v := by field_simp <;> ring
    _ ≤ Δ / a := by gcongr <;> linarith

theorem samplerRadius_mesh (a u v Δ : ℝ) (ha : 0 < a) (ha1 : a ≤ 1)
    (hv : a ≤ v) (hvu : v ≤ u) (hu : u ≤ 1 - a) (hΔ : u - v ≤ Δ) :
    |Real.sqrt (-Real.log v) - Real.sqrt (-Real.log u)| ≤ Δ / a ^ 2 := by
  have hv0 : 0 < v := ha.trans_le hv
  have hu0 : 0 < u := hv0.trans_le hvu
  have hlogu := Real.log_le_sub_one_of_pos hu0
  have hlogv := Real.log_le_sub_one_of_pos hv0
  have hTu : a ≤ -Real.log u := by linarith
  have hTv : a ≤ -Real.log v := by linarith
  have hTu0 : 0 ≤ -Real.log u := by linarith
  have hTv0 : 0 ≤ -Real.log v := by linarith
  have hroot : a ≤ Real.sqrt (-Real.log u) := by
    apply (sq_le_sq₀ ha.le (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hTu0]
    nlinarith
  have herr := samplerLog_mesh a u v Δ ha hv hvu hΔ
  have hfactor : (Real.sqrt (-Real.log v) - Real.sqrt (-Real.log u)) *
      (Real.sqrt (-Real.log v) + Real.sqrt (-Real.log u)) = Real.log u - Real.log v := by
    nlinarith [Real.sq_sqrt hTu0, Real.sq_sqrt hTv0]
  have hprod : |Real.sqrt (-Real.log v) - Real.sqrt (-Real.log u)| *
      (Real.sqrt (-Real.log v) + Real.sqrt (-Real.log u)) ≤ Δ / a := by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
      ← abs_mul, hfactor]
    exact herr
  have hden : a ≤ Real.sqrt (-Real.log v) + Real.sqrt (-Real.log u) := by
    linarith [Real.sqrt_nonneg (-Real.log v)]
  have hout : |Real.sqrt (-Real.log v) - Real.sqrt (-Real.log u)| ≤ (Δ / a) / a := by
    apply (le_div_iff₀ ha).mpr
    have hw := mul_le_mul_of_nonneg_left hden
      (abs_nonneg (Real.sqrt (-Real.log v) - Real.sqrt (-Real.log u)))
    linarith
  exact hout.trans_eq (by ring)

theorem samplerDyadic_angular_size (ell : ℕ) (hell : 3 ≤ ell) :
    13 * ((ell : ℝ) + 1) * dyadicValue ell ^ 2 ≤ 1 := by
  have hn : 13 * (ell + 1) ≤ 4 ^ ell := by
    induction ell, hell using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      calc
        13 * (k + 1 + 1) ≤ 4 * (13 * (k + 1)) := by omega
        _ ≤ 4 * 4 ^ k := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (k + 1) := by rw [pow_succ]; ring
  have hreal : 13 * ((ell : ℝ) + 1) ≤ (4 : ℝ) ^ ell := by exact_mod_cast hn
  have hid : (4 : ℝ) ^ ell * dyadicValue ell ^ 2 = 1 := by
    have h4 : (4 : ℝ) ^ ell = ((2 : ℝ) ^ ell) ^ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_mul]
      congr 1
      omega
    rw [h4, dyadicValue, zpow_neg, zpow_natCast]
    field_simp
  have h := mul_le_mul_of_nonneg_right hreal (sq_nonneg (dyadicValue ell))
  simpa only [hid] using h

end SchurFormal
