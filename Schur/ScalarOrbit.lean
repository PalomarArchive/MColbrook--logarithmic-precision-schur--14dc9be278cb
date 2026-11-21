module

public import Schur.ScalarNewton

/-!
# Uniform scalar Newton orbit bounds

This is the complete scalar-orbit lemma used in the contour argument.
The constant is the manuscript's B=(R0+1)^2/a. The results concern exact
complex arithmetic and do not assert finite-precision matrix stability.
-/

public section

namespace SchurFormal

@[expose] noncomputable def scalarOrbitBound (R0 a : ℝ) : ℝ := (R0 + 1) ^ 2 / a

theorem scalarOrbitBound_pos (R0 a : ℝ) (hR : 1 ≤ R0) (ha : 0 < a) :
    0 < scalarOrbitBound R0 a := by
  dsimp [scalarOrbitBound]
  positivity

theorem scalarOrbitBound_ge_four (R0 a : ℝ)
    (hR : 1 ≤ R0) (ha : 0 < a) (ha1 : a ≤ 1) :
    4 ≤ scalarOrbitBound R0 a := by
  apply (le_div_iff₀ ha).2
  nlinarith [sq_nonneg (R0 - 1)]

/-- The real part of the inverse Cayley map, with the Euclidean norm. -/
theorem scalarInverseCayley_re (w : ℂ) :
    (scalarInverseCayley w).re = (1 - ‖w‖ ^ 2) / ‖1 - w‖ ^ 2 := by
  simp only [scalarInverseCayley, Complex.div_re, Complex.add_re,
    Complex.sub_re, Complex.one_re, Complex.add_im, Complex.sub_im,
    Complex.one_im, Complex.sq_norm, Complex.normSq_apply]
  ring

theorem scalarInverseCayley_norm_le (w : ℂ) (hw : ‖w‖ < 1) :
    ‖scalarInverseCayley w‖ ≤ 2 / (1 - ‖w‖) := by
  have hnum : ‖1 + w‖ ≤ 2 := by
    have h := norm_add_le (1 : ℂ) w
    simp only [norm_one] at h
    linarith
  have htri : (1 : ℝ) ≤ ‖1 - w‖ + ‖w‖ := by
    calc
      (1 : ℝ) = ‖(1 - w) + w‖ := by simp
      _ ≤ ‖1 - w‖ + ‖w‖ := norm_add_le _ _
  have hden : 1 - ‖w‖ ≤ ‖1 - w‖ := by linarith
  dsimp [scalarInverseCayley]
  rw [norm_div]
  calc
    _ ≤ 2 / ‖1 - w‖ := div_le_div_of_nonneg_right hnum (norm_nonneg _)
    _ ≤ 2 / (1 - ‖w‖) :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hden

theorem scalarInverseCayley_re_ge (w : ℂ) (hw : ‖w‖ < 1) :
    (1 - ‖w‖) / 2 ≤ (scalarInverseCayley w).re := by
  have hn : 0 ≤ ‖w‖ := norm_nonneg _
  have hd : 0 < ‖1 - w‖ :=
    norm_pos_iff.mpr (one_sub_ne_zero_of_norm_lt_one w hw)
  have htri : ‖1 - w‖ ≤ 1 + ‖w‖ := by
    simpa only [norm_one] using norm_sub_le (1 : ℂ) w
  have hsquare : ‖1 - w‖ ^ 2 ≤ (1 + ‖w‖) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr htri)
      (show 0 ≤ 1 + ‖w‖ + ‖1 - w‖ by positivity)]
  have hden : ‖1 - w‖ ^ 2 ≤ 2 * (1 + ‖w‖) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hw.le)
      (show 0 ≤ 1 + ‖w‖ by positivity)]
  have hmul := mul_le_mul_of_nonneg_left hden (sub_nonneg.mpr hw.le)
  rw [scalarInverseCayley_re]
  apply (le_div_iff₀ (by positivity : 0 < ‖1 - w‖ ^ 2)).2
  nlinarith [hmul]

/-- The exact norm identity that supplies the initial Cayley margin. -/
theorem scalarCayley_norm_identity (z : ℂ) (hz : 0 < z.re) :
    (1 - ‖scalarCayley z‖ ^ 2) * ‖z + 1‖ ^ 2 = 4 * z.re := by
  have hden : z + 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  have hn : ‖z + 1‖ ≠ 0 := norm_ne_zero_iff.mpr hden
  dsimp [scalarCayley]
  rw [norm_div, div_pow]
  field_simp
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.add_re,
    Complex.sub_im, Complex.add_im, Complex.one_re, Complex.one_im, sub_zero, add_zero]
  ring

/-- The initial distance from the unit circle is at least 2/B. -/
theorem scalarCayley_margin (z : ℂ) (R0 a : ℝ)
    (hR : 1 ≤ R0) (ha : 0 < a)
    (hzNorm : ‖z‖ ≤ R0) (hzRe : a ≤ z.re) :
    2 / scalarOrbitBound R0 a ≤ 1 - ‖scalarCayley z‖ := by
  have hz : 0 < z.re := lt_of_lt_of_le ha hzRe
  have hw := scalarCayley_norm_lt_one z hz
  have hw0 : 0 ≤ ‖scalarCayley z‖ := norm_nonneg _
  have hid := scalarCayley_norm_identity z hz
  have hden : ‖z + 1‖ ≤ R0 + 1 := by
    have h := norm_add_le z (1 : ℂ)
    simp only [norm_one] at h
    linarith
  have hdenSq : ‖z + 1‖ ^ 2 ≤ (R0 + 1) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hden)
      (show 0 ≤ R0 + 1 + ‖z + 1‖ by positivity)]
  have hdiff : 0 ≤ 1 - ‖scalarCayley z‖ ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hw.le)
      (show 0 ≤ 1 + ‖scalarCayley z‖ by positivity)]
  have hprod := mul_le_mul_of_nonneg_left hdenSq hdiff
  have hfactor : 1 - ‖scalarCayley z‖ ^ 2 ≤ 2 * (1 - ‖scalarCayley z‖) := by
    nlinarith [sq_nonneg (1 - ‖scalarCayley z‖)]
  have hprod2 := mul_le_mul_of_nonneg_right hfactor (sq_nonneg (R0 + 1))
  have hbound : 2 * a ≤ (1 - ‖scalarCayley z‖) * (R0 + 1) ^ 2 := by
    nlinarith [hid, hprod, hprod2]
  apply (div_le_iff₀ (scalarOrbitBound_pos R0 a hR ha)).2
  dsimp [scalarOrbitBound]
  rw [← mul_div_assoc]
  exact (le_div_iff₀ ha).2 hbound

/-- Repeated squaring does not increase a norm already at most one. -/
theorem scalarCayleyPower_norm_le (w : ℂ) (hw : ‖w‖ ≤ 1) (j : ℕ) :
    ‖w ^ (2 ^ j)‖ ≤ ‖w‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hexp : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    rw [hexp, pow_mul, norm_pow]
    have hnorm := norm_nonneg (w ^ (2 ^ j))
    have hone := ih.trans hw
    nlinarith [mul_nonneg hnorm (sub_nonneg.mpr hone)]

/-- Both uniform bounds in the positive half-plane. -/
theorem scalarOrbit_positive (z : ℂ) (R0 a : ℝ)
    (hR : 1 ≤ R0) (ha : 0 < a)
    (hzNorm : ‖z‖ ≤ R0) (hzRe : a ≤ z.re) (j : ℕ) :
    ‖(scalarNewton^[j]) z‖ ≤ scalarOrbitBound R0 a ∧
      (scalarOrbitBound R0 a)⁻¹ ≤ ((scalarNewton^[j]) z).re := by
  have hz : 0 < z.re := lt_of_lt_of_le ha hzRe
  have hw := scalarCayley_norm_lt_one z hz
  have hB := scalarOrbitBound_pos R0 a hR ha
  have hmargin := scalarCayley_margin z R0 a hR ha hzNorm hzRe
  have hp := scalarCayleyPower_norm_le (scalarCayley z) hw.le j
  have hpow := norm_pow_lt_one_of_norm_lt_one (scalarCayley z) hw (2 ^ j) (by positivity)
  have horbit : (scalarNewton^[j]) z = scalarInverseCayley ((scalarCayley z) ^ (2 ^ j)) :=
    (scalarNewton_iterate_formula z hz j)
  rw [horbit]
  constructor
  · calc
      _ ≤ 2 / (1 - ‖scalarCayley z ^ (2 ^ j)‖) := scalarInverseCayley_norm_le _ hpow
      _ ≤ 2 / (1 - ‖scalarCayley z‖) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
      _ ≤ scalarOrbitBound R0 a := by
        have hm := (div_le_iff₀ hB).mp hmargin
        apply (div_le_iff₀ (by linarith : 0 < 1 - ‖scalarCayley z‖)).2
        nlinarith [hm]
  · have hr := scalarInverseCayley_re_ge ((scalarCayley z) ^ (2 ^ j)) hpow
    have hm := (div_le_iff₀ hB).mp hmargin
    have hreal : (scalarOrbitBound R0 a)⁻¹ ≤ (1 - ‖scalarCayley z‖) / 2 := by
      have htwo : 2 / scalarOrbitBound R0 a = 2 * (scalarOrbitBound R0 a)⁻¹ := by ring
      rw [htwo] at hmargin
      linarith
    linarith

/-- The manuscript's full scalar-orbit lemma, including the negative half-plane. -/
theorem scalarOrbit (z : ℂ) (R0 a : ℝ)
    (hR : 1 ≤ R0) (ha : 0 < a) (ha1 : a ≤ 1)
    (hzNorm : ‖z‖ ≤ R0) (hzRe : a ≤ |z.re|) (j : ℕ) :
    4 ≤ scalarOrbitBound R0 a ∧
    ‖(scalarNewton^[j]) z‖ ≤ scalarOrbitBound R0 a ∧
      (scalarOrbitBound R0 a)⁻¹ ≤ |((scalarNewton^[j]) z).re| := by
  refine ⟨scalarOrbitBound_ge_four R0 a hR ha ha1, ?_⟩
  by_cases hsign : 0 ≤ z.re
  · have hzPos : a ≤ z.re := by simpa only [abs_of_nonneg hsign] using hzRe
    have h := scalarOrbit_positive z R0 a hR ha hzNorm hzPos j
    exact ⟨h.1, h.2.trans (le_abs_self _)⟩
  · have hzNeg : a ≤ (-z).re := by
      simpa only [Complex.neg_re, abs_of_neg (lt_of_not_ge hsign)] using hzRe
    have h := scalarOrbit_positive (-z) R0 a hR ha (by simpa only [norm_neg] using hzNorm) hzNeg j
    constructor
    · simpa only [scalarNewton_iterate_neg, norm_neg] using h.1
    · have hr := h.2.trans (le_abs_self _)
      simpa only [scalarNewton_iterate_neg, Complex.neg_re, abs_neg] using hr

end SchurFormal
