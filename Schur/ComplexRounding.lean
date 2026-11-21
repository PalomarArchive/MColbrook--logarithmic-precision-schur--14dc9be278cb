module

public import Schur.Rounding
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Complex addition and multiplication with each real component rounded.
The multiplication uses four rounded real products and two rounded sums.
Multiplication by I below denotes the exact interchange and sign change of
stored components, rather than another general complex multiplication. -/

public section

namespace SchurFormal

@[expose] noncomputable def roundingUnit (b : ℕ) : ℝ := (2 : ℝ) ^ (-(b : ℤ))

@[expose] noncomputable def roundComplex (b : ℕ) (z : ℂ) : ℂ :=
  ⟨realValue (roundBits b z.re), realValue (roundBits b z.im)⟩

@[expose] noncomputable def roundComplexAdd (b : ℕ) (z w : ℂ) : ℂ :=
  roundComplex b (z + w)

@[expose] noncomputable def roundComplexMul (b : ℕ) (z w : ℂ) : ℂ :=
  roundComplex b (roundComplex b ((z.re : ℂ) * w) +
    Complex.I * roundComplex b ((z.im : ℂ) * w))

theorem roundingUnit_pos (b : ℕ) : 0 < roundingUnit b := by
  unfold roundingUnit
  positivity

theorem roundingUnit_le_quarter (b : ℕ) (hb : 2 ≤ b) : roundingUnit b ≤ 1 / 4 := by
  have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (show -(b : ℤ) ≤ (-2 : ℤ) by omega)
  norm_num at h
  simpa [roundingUnit, zpow_neg] using h

theorem roundComplex_fits (b : ℕ) (hb : 2 ≤ b) (z : ℂ) :
    fitsPrecision b (roundBits b z.re) ∧ fitsPrecision b (roundBits b z.im) :=
  ⟨(roundBits_correct b hb z.re).1, (roundBits_correct b hb z.im).1⟩

theorem roundComplex_error (b : ℕ) (hb : 2 ≤ b) (z : ℂ) :
    ‖roundComplex b z - z‖ ≤ roundingUnit b * ‖z‖ := by
  let E := roundComplex b z - z
  have hu := (roundingUnit_pos b).le
  have hre : |E.re| ≤ roundingUnit b * |z.re| := by
    simpa only [E, Complex.sub_re, roundComplex, roundingUnit] using
      (roundBits_correct b hb z.re).2
  have him : |E.im| ≤ roundingUnit b * |z.im| := by
    simpa only [E, Complex.sub_im, roundComplex, roundingUnit] using
      (roundBits_correct b hb z.im).2
  have hre2 : E.re ^ 2 ≤ roundingUnit b ^ 2 * z.re ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg E.re)
      (mul_nonneg hu (abs_nonneg z.re))).mpr hre
    simpa only [mul_pow, sq_abs] using h
  have him2 : E.im ^ 2 ≤ roundingUnit b ^ 2 * z.im ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg E.im)
      (mul_nonneg hu (abs_nonneg z.im))).mpr him
    simpa only [mul_pow, sq_abs] using h
  have hsq : ‖E‖ ^ 2 ≤ (roundingUnit b * ‖z‖) ^ 2 := by
    simp only [mul_pow, Complex.sq_norm, Complex.normSq_apply]
    nlinarith [hre2, him2]
  exact (sq_le_sq₀ (norm_nonneg E) (mul_nonneg hu (norm_nonneg z))).mp hsq

theorem roundComplex_norm (b : ℕ) (hb : 2 ≤ b) (z : ℂ) :
    ‖roundComplex b z‖ ≤ (1 + roundingUnit b) * ‖z‖ := by
  have h := norm_add_le (roundComplex b z - z) z
  have he := roundComplex_error b hb z
  simpa only [sub_add_cancel] using h.trans
    (show ‖roundComplex b z - z‖ + ‖z‖ ≤ (1 + roundingUnit b) * ‖z‖ by nlinarith)

theorem roundComplex_zero (b : ℕ) : roundComplex b 0 = 0 := by
  apply Complex.ext <;> simp [roundComplex, roundBits, floatZero, realValue]

theorem roundComplexAdd_error (b : ℕ) (hb : 2 ≤ b) (z w : ℂ) :
    ‖roundComplexAdd b z w - (z + w)‖ ≤ roundingUnit b * (‖z‖ + ‖w‖) := by
  exact (roundComplex_error b hb (z + w)).trans
    (mul_le_mul_of_nonneg_left (norm_add_le z w) (roundingUnit_pos b).le)

/-- Four rounded real products followed by two rounded real additions satisfy
a normwise complex product bound with coefficient four. -/
theorem roundComplexMul_error (b : ℕ) (hb : 2 ≤ b) (z w : ℂ) :
    ‖roundComplexMul b z w - z * w‖ ≤ 4 * roundingUnit b * ‖z‖ * ‖w‖ := by
  let u := roundingUnit b
  let P := roundComplex b ((z.re : ℂ) * w)
  let R := roundComplex b ((z.im : ℂ) * w)
  let t := P + Complex.I * R
  have hu : 0 ≤ u := (roundingUnit_pos b).le
  have hquarter : u ≤ 1 / 4 := roundingUnit_le_quarter b hb
  have hP : ‖P - (z.re : ℂ) * w‖ ≤ u * ‖z‖ * ‖w‖ := by
    have h := roundComplex_error b hb ((z.re : ℂ) * w)
    have hc := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) (norm_nonneg w)) hu
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
    simpa only [P, u, mul_assoc] using h.trans hc
  have hR : ‖R - (z.im : ℂ) * w‖ ≤ u * ‖z‖ * ‖w‖ := by
    have h := roundComplex_error b hb ((z.im : ℂ) * w)
    have hc := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm z) (norm_nonneg w)) hu
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
    simpa only [R, u, mul_assoc] using h.trans hc
  have hz : z = (z.re : ℂ) + Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp
  have hprod : z * w = (z.re : ℂ) * w + Complex.I * ((z.im : ℂ) * w) := by
    conv_lhs => rw [hz]
    ring
  have hidentity : t - z * w = (P - (z.re : ℂ) * w) +
      Complex.I * (R - (z.im : ℂ) * w) := by
    dsimp [t]
    rw [hprod]
    ring
  have ht : ‖t - z * w‖ ≤ 2 * u * ‖z‖ * ‖w‖ := by
    rw [hidentity]
    have h := norm_add_le (P - (z.re : ℂ) * w)
      (Complex.I * (R - (z.im : ℂ) * w))
    simp only [norm_mul, Complex.norm_I, one_mul] at h
    linarith
  have htnorm : ‖t‖ ≤ (1 + 2 * u) * (‖z‖ * ‖w‖) := by
    have h := norm_add_le (t - z * w) (z * w)
    simp only [sub_add_cancel, norm_mul] at h
    nlinarith [h, ht]
  have hfinal := roundComplex_error b hb t
  have hfinal' : ‖roundComplex b t - t‖ ≤ u * ((1 + 2 * u) * (‖z‖ * ‖w‖)) :=
    hfinal.trans (mul_le_mul_of_nonneg_left htnorm hu)
  have hsum := norm_add_le (roundComplex b t - t) (t - z * w)
  have hcancel : (roundComplex b t - t) + (t - z * w) = roundComplex b t - z * w := by ring
  rw [hcancel] at hsum
  have husq := mul_le_mul_of_nonneg_right hquarter hu
  have hcoeff : u * (1 + 2 * u) + 2 * u ≤ 4 * u := by nlinarith
  have htotal := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (norm_nonneg z) (norm_nonneg w))
  change ‖roundComplex b t - z * w‖ ≤ _
  nlinarith [hsum, hfinal', ht, htotal]

end SchurFormal
