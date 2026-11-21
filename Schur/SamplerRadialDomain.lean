module

public import Schur.SamplerPrecisionBudget
public import Mathlib.Tactic

/-! Analytic domain consequences of the accepted radial endpoint. -/

public section
namespace SchurFormal

theorem samplerDyadic_le_quarter (ell : ℕ) (hell : 2 ≤ ell) : dyadicValue ell ≤ 1 / 4 := by
  have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (show -(ell : ℤ) ≤ -2 by omega)
  norm_num at h
  simpa only [dyadicValue, zpow_neg, zpow_natCast] using h

theorem samplerAcceptedRadial_domain (ell : ℕ) (v : ℝ) (e : ℤ)
    (hv : 1 ≤ v) (hv2 : v ≤ 2)
    (hlo : 2 * dyadicValue ell ≤ v * (2 : ℝ) ^ e)
    (hhi : v * (2 : ℝ) ^ e ≤ 1 - 2 * dyadicValue ell) :
    |(e : ℝ)| ≤ (ell : ℝ) ∧
      2 * dyadicValue ell ≤ -Real.log (v * (2 : ℝ) ^ e) ∧
      -Real.log (v * (2 : ℝ) ^ e) ≤ (ell : ℝ) := by
  let a := dyadicValue ell
  let p := (2 : ℝ) ^ e
  let x := v * p
  have ha : 0 < a := by dsimp [a, dyadicValue]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  have hx : 0 < x := by dsimp [x]; positivity
  have hxp : p ≤ x := by dsimp [x]; nlinarith
  have hx1 : x < 1 := by change x ≤ 1 - 2 * a at hhi; linarith
  have hep : e ≤ 0 := by
    by_contra he
    have he0 : (0 : ℤ) ≤ e := by omega
    have hz := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he0
    norm_num only [zpow_zero] at hz
    change 1 ≤ p at hz
    linarith
  have hap : a ≤ p := by
    have h := mul_le_mul_of_nonneg_right hv2 hp.le
    change 2 * a ≤ x at hlo
    change x ≤ 2 * p at h
    linarith
  have hel : -(ell : ℤ) ≤ e := by
    by_contra he
    have hz := zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2)
      (show e < -(ell : ℤ) by omega)
    change p < a at hz
    linarith
  have heReal : |(e : ℝ)| ≤ (ell : ℝ) := by
    have hlow : -(ell : ℝ) ≤ (e : ℝ) := by exact_mod_cast hel
    have hhigh : (e : ℝ) ≤ 0 := by exact_mod_cast hep
    rw [abs_of_nonpos hhigh]
    linarith
  have hTlo : 2 * a ≤ -Real.log x := by
    have h := Real.log_le_sub_one_of_pos hx
    change x ≤ 1 - 2 * a at hhi
    linarith
  have hax : a ≤ x := hap.trans hxp
  have hlog := Real.log_le_log ha hax
  have hloga : Real.log a = -(ell : ℝ) * Real.log 2 := by
    dsimp [a, dyadicValue]
    rw [Real.log_zpow]
    simp
  have hlog2 : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h
    exact h
  have hw := mul_le_mul_of_nonneg_left hlog2 (show (0 : ℝ) ≤ ell by positivity)
  have hThi : -Real.log x ≤ (ell : ℝ) := by nlinarith
  exact ⟨heReal, hTlo, hThi⟩

end SchurFormal
