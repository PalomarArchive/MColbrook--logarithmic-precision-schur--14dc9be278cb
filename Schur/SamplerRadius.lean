module

public import Schur.SamplerRangeLog
public import Mathlib.Tactic

/-! The actual rounded radius and its positivity guard. -/

public section
namespace SchurFormal

@[expose] noncomputable def samplerRadius (b J : ℕ) (v : ℝ) (e : ℤ) : ℝ :=
  qrRoundReal b (Real.sqrt (-samplerRangeLog b J v e))

theorem samplerRadius_bounds (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (v : ℝ) (e : ℤ)
    (ell a : ℝ) (hell : 0 ≤ ell) (ha : 0 < a) (ha1 : a ≤ 1 / 4)
    (he : |(e : ℝ)| ≤ ell) (hv : 1 ≤ v) (hv2 : v ≤ 2)
    (hu : roundingUnit b ≤ 1 / 64)
    (hsmall : (J : ℝ) * roundingUnit b ≤ 1 / 64)
    (hsmall2 : (J : ℝ) ^ 2 * roundingUnit b ≤ 1 / 64)
    (hTlo : 2 * a ≤ -Real.log (v * (2 : ℝ) ^ e))
    (hThi : -Real.log (v * (2 : ℝ) ^ e) ≤ ell)
    (hbudget : 128 * (ell + 1) * ((J : ℝ) + 1) ^ 2 * roundingUnit b +
      (ell + 1) * (1 / 9 : ℝ) ^ J ≤ a / 4) :
    0 < -samplerRangeLog b J v e ∧
      |samplerRadius b J v e| ≤ 2 * (ell + 1) ∧
      Real.sqrt (-Real.log (v * (2 : ℝ) ^ e)) ≤ ell + 1 ∧
      |samplerRadius b J v e - Real.sqrt (-Real.log (v * (2 : ℝ) ^ e))| ≤
        roundingUnit b * (ell + 1) +
        (128 * (ell + 1) * ((J : ℝ) + 1) ^ 2 * roundingUnit b +
          (ell + 1) * (1 / 9 : ℝ) ^ J) / a := by
  let T := -Real.log (v * (2 : ℝ) ^ e)
  let S := -samplerRangeLog b J v e
  let H := ell + 1
  let E := 128 * (ell + 1) * ((J : ℝ) + 1) ^ 2 * roundingUnit b +
    (ell + 1) * (1 / 9 : ℝ) ^ J
  have hu0 := (roundingUnit_pos b).le
  have hH : 1 ≤ H := by dsimp [H]; linarith
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have herr : |S - T| ≤ E := by
    simpa only [S, T, neg_sub_neg, abs_sub_comm] using
      samplerRangeLog_error_original b hb J v e ell hell he hv hv2 hu hsmall hsmall2
  have hSpos : 0 < S := by
    have hlow := (abs_le.mp herr).1
    change 2 * a ≤ T at hTlo
    change E ≤ a / 4 at hbudget
    nlinarith
  have hTpos : 0 < T := by change 2 * a ≤ T at hTlo; nlinarith
  have hSH : S ≤ H := by
    have hhigh := (abs_le.mp herr).2
    change T ≤ ell at hThi
    change E ≤ a / 4 at hbudget
    dsimp [H]
    linarith
  have hTH : T ≤ H := by change T ≤ ell at hThi; dsimp [H]; linarith
  have hRootS : Real.sqrt S ≤ H := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith, by nlinarith⟩
  have hRootT : Real.sqrt T ≤ H := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith, by nlinarith⟩
  have hRootTa : a ≤ Real.sqrt T := by
    apply (sq_le_sq₀ ha.le (Real.sqrt_nonneg T)).mp
    rw [Real.sq_sqrt hTpos.le]
    change 2 * a ≤ T at hTlo
    nlinarith
  have hfactor : (Real.sqrt S - Real.sqrt T) * (Real.sqrt S + Real.sqrt T) = S - T := by
    nlinarith [Real.sq_sqrt hSpos.le, Real.sq_sqrt hTpos.le]
  have hprod : |Real.sqrt S - Real.sqrt T| * (Real.sqrt S + Real.sqrt T) ≤ E := by
    rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg S) (Real.sqrt_nonneg T)),
      ← abs_mul, hfactor]
    exact herr
  have hrootDiff : |Real.sqrt S - Real.sqrt T| ≤ E / a := by
    apply (le_div_iff₀ ha).mpr
    have hden : a ≤ Real.sqrt S + Real.sqrt T := by linarith [Real.sqrt_nonneg S]
    have hw := mul_le_mul_of_nonneg_left hden (abs_nonneg (Real.sqrt S - Real.sqrt T))
    linarith
  have hround : |qrRoundReal b (Real.sqrt S) - Real.sqrt S| ≤ roundingUnit b * H := by
    have hr := qrRoundReal_error b hb (Real.sqrt S)
    rw [abs_of_nonneg (Real.sqrt_nonneg S)] at hr
    exact hr.trans (mul_le_mul_of_nonneg_left hRootS hu0)
  have hn : |qrRoundReal b (Real.sqrt S)| ≤ 2 * H := by
    have ht := abs_add_le (qrRoundReal b (Real.sqrt S) - Real.sqrt S) (Real.sqrt S)
    rw [sub_add_cancel, abs_of_nonneg (Real.sqrt_nonneg S)] at ht
    have hw := mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ H)
    nlinarith
  have hout : |qrRoundReal b (Real.sqrt S) - Real.sqrt T| ≤ roundingUnit b * H + E / a :=
    (abs_sub_le _ _ _).trans (add_le_add hround hrootDiff)
  exact ⟨hSpos, hn, hRootT, hout⟩

end SchurFormal
