module

public import Schur.HouseholderNorm
public import Mathlib.Tactic

/-! The concrete scalar complex division used by triangular substitution.
The numerator uses four rounded real products and two rounded sums. -/

public section

namespace SchurFormal

open scoped ComplexConjugate

@[expose] noncomputable def inverseNumerator (b : ℕ) (z w : ℂ) : ℂ :=
  roundComplex b (roundComplex b ((w.re : ℂ) * z) -
    Complex.I * roundComplex b ((w.im : ℂ) * z))

theorem inverseNumerator_error (b : ℕ) (hb : 2 ≤ b) (z w : ℂ) :
    ‖inverseNumerator b z w - z * conj w‖ ≤ 4 * roundingUnit b * ‖z‖ * ‖w‖ := by
  let u := roundingUnit b
  let P := roundComplex b ((w.re : ℂ) * z)
  let R := roundComplex b ((w.im : ℂ) * z)
  let t := P - Complex.I * R
  have hu : 0 ≤ u := (roundingUnit_pos b).le
  have hquarter : u ≤ 1 / 4 := roundingUnit_le_quarter b hb
  have hP : ‖P - (w.re : ℂ) * z‖ ≤ u * ‖z‖ * ‖w‖ := by
    have h := roundComplex_error b hb ((w.re : ℂ) * z)
    have hc := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm w) (norm_nonneg z)) hu
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
    change ‖P - (w.re : ℂ) * z‖ ≤ _
    nlinarith
  have hR : ‖R - (w.im : ℂ) * z‖ ≤ u * ‖z‖ * ‖w‖ := by
    have h := roundComplex_error b hb ((w.im : ℂ) * z)
    have hc := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm w) (norm_nonneg z)) hu
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h
    change ‖R - (w.im : ℂ) * z‖ ≤ _
    nlinarith
  have hw : conj w = (w.re : ℂ) - Complex.I * (w.im : ℂ) := by
    apply Complex.ext <;> simp
  have hprod : z * conj w = (w.re : ℂ) * z - Complex.I * ((w.im : ℂ) * z) := by
    rw [hw]
    ring
  have hid : t - z * conj w = (P - (w.re : ℂ) * z) -
      Complex.I * (R - (w.im : ℂ) * z) := by
    dsimp [t]
    rw [hprod]
    ring
  have ht : ‖t - z * conj w‖ ≤ 2 * u * ‖z‖ * ‖w‖ := by
    rw [hid]
    have h := norm_sub_le (P - (w.re : ℂ) * z)
      (Complex.I * (R - (w.im : ℂ) * z))
    simp only [norm_mul, Complex.norm_I, one_mul] at h
    linarith
  have htnorm : ‖t‖ ≤ (1 + 2 * u) * (‖z‖ * ‖w‖) := by
    have h := norm_add_le (t - z * conj w) (z * conj w)
    simp only [sub_add_cancel, norm_mul, Complex.norm_conj] at h
    nlinarith
  have hfinal := roundComplex_error b hb t
  have hfinal' : ‖roundComplex b t - t‖ ≤ u * ((1 + 2 * u) * (‖z‖ * ‖w‖)) :=
    hfinal.trans (mul_le_mul_of_nonneg_left htnorm hu)
  have hsum := norm_add_le (roundComplex b t - t) (t - z * conj w)
  rw [sub_add_sub_cancel] at hsum
  have hcoeff : u * (1 + 2 * u) + 2 * u ≤ 4 * u := by nlinarith
  have htotal := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg (norm_nonneg z) (norm_nonneg w))
  change ‖roundComplex b t - z * conj w‖ ≤ _
  nlinarith [hsum, hfinal', ht, htotal]

@[expose] noncomputable def inverseComplexDiv (b : ℕ) (z w : ℂ) : ℂ :=
  roundComplex b (inverseNumerator b z w / (qrRoundedAbsSq b w : ℂ))

theorem inverseComplexDiv_den_nonzero (b : ℕ) (hb : 2 ≤ b) (w : ℂ) (hw : w ≠ 0) :
    qrRoundedAbsSq b w ≠ 0 :=
  (qrRoundedAbsSq_eq_zero_iff b hb w).not.mpr hw

theorem inverseComplexDiv_error (b : ℕ) (hb : 2 ≤ b) (z w : ℂ) (hw : w ≠ 0)
    (hsmall : roundingUnit b ≤ 1 / 64) :
    ‖inverseComplexDiv b z w - z / w‖ ≤ 16 * roundingUnit b * ‖z / w‖ := by
  let u := roundingUnit b
  let d := qrRoundedAbsSq b w
  let N := inverseNumerator b z w
  let q := z / w
  let s := ‖w‖ ^ 2
  have hu : 0 ≤ u := (roundingUnit_pos b).le
  have hs : 0 < s := sq_pos_of_pos (norm_pos_iff.mpr hw)
  have hdnonneg : 0 ≤ d := qrRoundedAbsSq_nonneg b hb w
  have hdne : d ≠ 0 := inverseComplexDiv_den_nonzero b hb w hw
  have hdpos : 0 < d := lt_of_le_of_ne hdnonneg (Ne.symm hdne)
  have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hdne
  have hwnorm : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hden : |d - s| ≤ 3 * u * s := qrRoundedAbsSq_error b hb w
  have hlower : 3 / 4 * s ≤ d := by
    have hlo := (abs_le.mp hden).1
    have hbound := mul_le_mul_of_nonneg_right hsmall hs.le
    change u * s ≤ _ at hbound
    nlinarith
  have hqnorm : ‖q‖ * s = ‖z‖ * ‖w‖ := by
    dsimp [q, s]
    rw [norm_div]
    field_simp [hwnorm]
  have hscale : q * (s : ℂ) = z * conj w := by
    have hsq : conj w * w = (s : ℂ) := by
      simpa only [s, Complex.ofReal_pow] using Complex.conj_mul' w
    calc
      _ = (z / w) * (conj w * w) := by rw [hsq]
      _ = _ := by field_simp
  have hN : ‖N - q * (s : ℂ)‖ ≤ 4 * u * ‖q‖ * s := by
    have he : ‖N - q * (s : ℂ)‖ ≤ 4 * u * (‖z‖ * ‖w‖) := by
      simpa only [N, hscale, u, mul_assoc] using inverseNumerator_error b hb z w
    rw [← hqnorm] at he
    simpa only [mul_assoc] using he
  have hqs : 0 ≤ ‖q‖ * s := mul_nonneg (norm_nonneg q) hs.le
  have hNs : ‖N‖ ≤ 2 * (‖q‖ * s) := by
    have ht := norm_add_le (N - q * (s : ℂ)) (q * (s : ℂ))
    simp only [sub_add_cancel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hs] at ht
    have hbound := mul_le_mul_of_nonneg_right hsmall (mul_nonneg (norm_nonneg q) hs.le)
    change u * (‖q‖ * s) ≤ _ at hbound
    nlinarith
  have hres : ‖N - q * (d : ℂ)‖ ≤ 7 * u * ‖q‖ * s := by
    have hid : N - q * (d : ℂ) = (N - q * (s : ℂ)) + q * ((s - d : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hid]
    have ht := norm_add_le (N - q * (s : ℂ)) (q * ((s - d : ℝ) : ℂ))
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm s d] at ht
    have hweighted := mul_le_mul_of_nonneg_left hden (norm_nonneg q)
    nlinarith
  have hquot : ‖N / (d : ℂ)‖ * d = ‖N‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdpos]
    exact div_mul_cancel₀ _ hdne
  have hexact : ‖N / (d : ℂ) - q‖ * d = ‖N - q * (d : ℂ)‖ := by
    have hid : (N / (d : ℂ) - q) * (d : ℂ) = N - q * (d : ℂ) := by field_simp
    calc
      _ = ‖(N / (d : ℂ) - q) * (d : ℂ)‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hdpos]
      _ = _ := by rw [hid]
  have hround := mul_le_mul_of_nonneg_right (roundComplex_error b hb (N / (d : ℂ))) hdpos.le
  have hround' : ‖roundComplex b (N / (d : ℂ)) - N / (d : ℂ)‖ * d ≤ 2 * u * ‖q‖ * s := by
    have h1 : ‖roundComplex b (N / (d : ℂ)) - N / (d : ℂ)‖ * d ≤ u * ‖N‖ := by
      simpa only [mul_assoc, hquot] using hround
    have h2 := mul_le_mul_of_nonneg_left hNs hu
    nlinarith
  have ht := norm_add_le (roundComplex b (N / (d : ℂ)) - N / (d : ℂ)) (N / (d : ℂ) - q)
  rw [sub_add_sub_cancel] at ht
  have hweighted := mul_le_mul_of_nonneg_right ht hdpos.le
  have he : ‖roundComplex b (N / (d : ℂ)) - q‖ * d ≤ 9 * u * ‖q‖ * s := by
    nlinarith [hweighted, hround', hexact, hres]
  have htarget := mul_le_mul_of_nonneg_left hlower (by positivity : 0 ≤ 16 * u * ‖q‖)
  have hnonneg : 0 ≤ u * ‖q‖ * s := by positivity
  change ‖roundComplex b (N / (d : ℂ)) - q‖ ≤ 16 * u * ‖q‖
  nlinarith [he, htarget, hnonneg]

theorem inverseComplexDiv_residual (b : ℕ) (hb : 2 ≤ b) (z w : ℂ) (hw : w ≠ 0)
    (hsmall : roundingUnit b ≤ 1 / 64) :
    ‖w * inverseComplexDiv b z w - z‖ ≤ 16 * roundingUnit b * ‖z‖ := by
  have hid : w * (inverseComplexDiv b z w - z / w) = w * inverseComplexDiv b z w - z := by
    field_simp
  have hnorm : ‖z / w‖ * ‖w‖ = ‖z‖ := by
    rw [norm_div]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw)
  rw [← hid, norm_mul]
  calc
    _ ≤ ‖w‖ * (16 * roundingUnit b * ‖z / w‖) :=
      mul_le_mul_of_nonneg_left (inverseComplexDiv_error b hb z w hw hsmall) (norm_nonneg w)
    _ = 16 * roundingUnit b * ‖z‖ := by
      rw [show ‖w‖ * (16 * roundingUnit b * ‖z / w‖) =
        16 * roundingUnit b * (‖z / w‖ * ‖w‖) by ring, hnorm]

end SchurFormal
