module

public import Schur.MatrixPartialFractions
public import Schur.HFCResolventDecay
public import Schur.SpectrumEnclosure

/-! Uniform perturbation of every exact Newton iterate, including defective
nearby matrices. This proof uses rational partial fractions on the imaginary
axis in place of a matrix contour functional calculus. -/

public section

open Polynomial
open scoped Matrix.Norms.L2Operator

namespace SchurFormal.MatrixNewtonHFC

theorem norm_one_sub_sq_of_re_zero (r : ℂ) (hr : r.re = 0) :
    ‖1 - r ^ 2‖ = 1 + r.im ^ 2 := by
  have he : (1 : ℂ) - r ^ 2 = ((1 + r.im ^ 2 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.one_re, pow_two, Complex.mul_re,
        Complex.ofReal_re, hr]
      ring
    · simp only [Complex.sub_im, Complex.one_im, pow_two, Complex.mul_im,
        Complex.ofReal_im, hr]
      ring
  rw [he]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + r.im ^ 2)]

theorem matrix_inv_neg_of_isUnit {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M) :
    (-M)⁻¹ = -M⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [neg_mul_neg]
  exact M.nonsing_inv_mul (M.isUnit_iff_isUnit_det.mp hM)

theorem spectralNorm_reverse_shift_inverse_difference {n : ℕ}
    (W₁ W₂ : Matrix (Fin n) (Fin n) ℂ) (r : ℂ)
    (h₁ : IsUnit (r • (1 : Matrix (Fin n) (Fin n) ℂ) - W₁))
    (h₂ : IsUnit (r • (1 : Matrix (Fin n) (Fin n) ℂ) - W₂)) :
    spectralNorm ((W₁ - r • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ -
      (W₂ - r • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) =
    spectralNorm ((r • (1 : Matrix (Fin n) (Fin n) ℂ) - W₁)⁻¹ -
      (r • (1 : Matrix (Fin n) (Fin n) ℂ) - W₂)⁻¹) := by
  have he₁ : W₁ - r • (1 : Matrix (Fin n) (Fin n) ℂ) = -(r • 1 - W₁) := by abel
  have he₂ : W₂ - r • (1 : Matrix (Fin n) (Fin n) ℂ) = -(r • 1 - W₂) := by abel
  rw [he₁, he₂, matrix_inv_neg_of_isUnit _ h₁, matrix_inv_neg_of_isUnit _ h₂]
  have he : -(r • (1 : Matrix (Fin n) (Fin n) ℂ) - W₁)⁻¹ -
      -(r • (1 : Matrix (Fin n) (Fin n) ℂ) - W₂)⁻¹ =
      -((r • (1 : Matrix (Fin n) (Fin n) ℂ) - W₁)⁻¹ -
        (r • (1 : Matrix (Fin n) (Fin n) ℂ) - W₂)⁻¹) := by abel
  rw [he, spectralNorm_eq_l2_opNorm, norm_neg, ← spectralNorm_eq_l2_opNorm]

theorem rationalNewton_lipschitz_of_weighted_poles {n : ℕ} (m : ℕ) (hm : 0 < m)
    (W₁ W₂ : Matrix (Fin n) (Fin n) ℂ)
    (hW₁ : hasImaginaryResolvent W₁) (hW₂ : hasImaginaryResolvent W₂)
    (C : ℝ) (hC : 0 ≤ C)
    (hweights : ∀ r ∈ (newtonDenominator m).roots,
      spectralNorm ((1 - r ^ 2) •
        ((W₁ - r • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ -
          (W₂ - r • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)) ≤ C * spectralNorm (W₁ - W₂)) :
    spectralNorm (rationalNewton m W₁ - rationalNewton m W₂) ≤
      (C + 2) * spectralNorm (W₁ - W₂) := by
  let s := (newtonDenominator m).roots
  let term (W : Matrix (Fin n) (Fin n) ℂ) (r : ℂ) :=
    (1 - r ^ 2) • (W - r • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ - W - r • 1
  let D := spectralNorm (W₁ - W₂)
  have hD : 0 ≤ D := spectralNorm_nonneg _
  have hterm : ∀ r ∈ s, spectralNorm (term W₁ r - term W₂ r) ≤ (C + 1) * D := by
    intro r hr
    have he : term W₁ r - term W₂ r = (1 - r ^ 2) •
        ((W₁ - r • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ -
          (W₂ - r • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹) - (W₁ - W₂) := by
      dsimp [term]
      rw [smul_sub]
      abel
    rw [he]
    exact (spectralNorm_sub_le _ _).trans (by
      have ht := hweights r hr
      dsimp [D] at *
      linarith)
  have hsum : spectralNorm (((s.map (term W₁)).sum) - ((s.map (term W₂)).sum)) ≤
      (s.card : ℝ) * ((C + 1) * D) := by
    rw [← Multiset.sum_map_sub]
    exact spectralNorm_multiset_sum_le_card s (fun r => term W₁ r - term W₂ r)
      ((C + 1) * D) hterm
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hcard : (s.card : ℝ) / (m : ℝ) ≤ 1 := by
    apply (div_le_one hmR).mpr
    exact_mod_cast newtonDenominator_roots_card_le m
  have hscalar : ‖(m : ℂ)⁻¹‖ = (m : ℝ)⁻¹ := by simp
  rw [rationalNewton_partialFractions m hm W₁ hW₁,
    rationalNewton_partialFractions m hm W₂ hW₂]
  change spectralNorm (W₁ + (m : ℂ)⁻¹ • (s.map (term W₁)).sum -
    (W₂ + (m : ℂ)⁻¹ • (s.map (term W₂)).sum)) ≤ _
  have he : W₁ + (m : ℂ)⁻¹ • (s.map (term W₁)).sum -
      (W₂ + (m : ℂ)⁻¹ • (s.map (term W₂)).sum) =
      (W₁ - W₂) + (m : ℂ)⁻¹ • ((s.map (term W₁)).sum - (s.map (term W₂)).sum) := by
    rw [smul_sub]
    abel
  rw [he]
  calc
    _ ≤ D + spectralNorm ((m : ℂ)⁻¹ •
        ((s.map (term W₁)).sum - (s.map (term W₂)).sum)) := spectralNorm_add_le _ _
    _ = D + (m : ℝ)⁻¹ * spectralNorm
        ((s.map (term W₁)).sum - (s.map (term W₂)).sum) := by
      rw [spectralNorm_smul, hscalar]
    _ ≤ D + (m : ℝ)⁻¹ * ((s.card : ℝ) * ((C + 1) * D)) :=
      add_le_add (le_refl D) (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hmR.le))
    _ = D + ((s.card : ℝ) / (m : ℝ)) * ((C + 1) * D) := by ring
    _ ≤ D + (C + 1) * D := by
      exact add_le_add (le_refl D) (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hcard
          (mul_nonneg (by linarith : 0 ≤ C + 1) hD))
    _ = (C + 2) * spectralNorm (W₁ - W₂) := by dsimp [D]; ring

theorem uniformNewton_coefficient_bound (K B : ℝ) (hK : 1 ≤ K) (hB : 4 ≤ B) :
    64 * K ^ 2 * B ^ 4 + 2 ≤ 4096 * K ^ 2 * B ^ 6 := by
  have hK2 : 1 ≤ K ^ 2 := by nlinarith
  have hB2 : 1 ≤ B ^ 2 := by nlinarith
  have hB4 : 1 ≤ B ^ 4 := by nlinarith [sq_nonneg (B ^ 2 - 1)]
  have hprod : 1 ≤ K ^ 2 * B ^ 4 := by
    nlinarith [mul_le_mul hK2 hB4 (by norm_num : (0 : ℝ) ≤ 1) (by positivity : 0 ≤ K ^ 2)]
  have hB46 : B ^ 4 ≤ B ^ 6 := by
    calc
      _ = B ^ 4 * 1 := by ring
      _ ≤ B ^ 4 * B ^ 2 := mul_le_mul_of_nonneg_left hB2 (by positivity)
      _ = _ := by ring
  have hKB46 := mul_le_mul_of_nonneg_left hB46 (by positivity : 0 ≤ K ^ 2)
  nlinarith

/-- Every exact Newton iterate is uniformly Lipschitz on the manuscript's
perturbation ball. The two nearby matrices may be defective. Their Newton
iterates' invertibility is part of the conclusion, not a hypothesis. -/
theorem matrixNewton_uniform_perturbation {n : ℕ} (hn : 0 < n)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (R0 a K : ℝ)
    (hR : 1 ≤ R0) (ha : 0 < a) (ha1 : a ≤ 1) (hK : 1 ≤ K)
    (hlamNorm : ∀ i, ‖lam i‖ ≤ R0) (hlamRe : ∀ i, a ≤ |(lam i).re|)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ K)
    (j : ℕ) (W₁ W₂ : Matrix (Fin n) (Fin n) ℂ)
    (hW₁ : spectralNorm (W₁ - (MatrixNewton.matrixNewton^[j])
      (MatrixNewton.similarDiagonal V lam)) ≤ 1 / (4 * K * scalarOrbitBound R0 a))
    (hW₂ : spectralNorm (W₂ - (MatrixNewton.matrixNewton^[j])
      (MatrixNewton.similarDiagonal V lam)) ≤ 1 / (4 * K * scalarOrbitBound R0 a)) (r : ℕ) :
    IsUnit ((MatrixNewton.matrixNewton^[r]) W₁) ∧
      IsUnit ((MatrixNewton.matrixNewton^[r]) W₂) ∧
      spectralNorm ((MatrixNewton.matrixNewton^[r]) W₁ -
        (MatrixNewton.matrixNewton^[r]) W₂) ≤
          4096 * K ^ 2 * (scalarOrbitBound R0 a) ^ 6 * spectralNorm (W₁ - W₂) := by
  let B := scalarOrbitBound R0 a
  let C := 64 * K ^ 2 * B ^ 4
  have hB : 0 < B := scalarOrbitBound_pos R0 a hR ha
  have hB4 : 4 ≤ B := scalarOrbitBound_ge_four R0 a hR ha ha1
  have hI₁ : hasImaginaryResolvent W₁ := by
    intro z hz
    have he : MatrixNewton.outsideOrbitRectangles B z := by
      apply Or.inl
      rw [hz, abs_zero]
      positivity
    exact (MatrixNewton.matrixNewton_nearby_exterior_resolvent hn V lam R0 a K
      hR ha ha1 hK hlamNorm hlamRe hV j W₁ hW₁ z he).1
  have hI₂ : hasImaginaryResolvent W₂ := by
    intro z hz
    have he : MatrixNewton.outsideOrbitRectangles B z := by
      apply Or.inl
      rw [hz, abs_zero]
      positivity
    exact (MatrixNewton.matrixNewton_nearby_exterior_resolvent hn V lam R0 a K
      hR ha ha1 hK hlamNorm hlamRe hV j W₂ hW₂ z he).1
  refine ⟨matrixNewton_iterate_isUnit_of_imaginary_resolvent W₁ hI₁ r,
    matrixNewton_iterate_isUnit_of_imaginary_resolvent W₂ hI₂ r, ?_⟩
  rw [matrixNewton_iterate_rational W₁ hI₁ r, matrixNewton_iterate_rational W₂ hI₂ r]
  have hweights : ∀ z ∈ (newtonDenominator (2 ^ r)).roots,
      spectralNorm ((1 - z ^ 2) •
        ((W₁ - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ -
          (W₂ - z • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)) ≤ C * spectralNorm (W₁ - W₂) := by
    intro z hz
    have hzre := newtonDenominator_root_re_zero (2 ^ r) (by positivity) z
      ((Polynomial.mem_roots (newtonDenominator_ne_zero (2 ^ r) (by positivity))).mp hz)
    have he : z = (z.im : ℂ) * Complex.I := by
      apply Complex.ext
      · simp [hzre]
      · simp
    have hw := MatrixNewton.matrixNewton_weighted_imaginary_resolvent_difference hn V lam R0 a K
      hR ha ha1 hK hlamNorm hlamRe hV j W₁ W₂ hW₁ hW₂ z.im
    rw [← he] at hw
    rw [spectralNorm_smul, norm_one_sub_sq_of_re_zero z hzre,
      spectralNorm_reverse_shift_inverse_difference W₁ W₂ z (hI₁ z hzre) (hI₂ z hzre)]
    exact hw
  have hrat := rationalNewton_lipschitz_of_weighted_poles (2 ^ r) (by positivity)
    W₁ W₂ hI₁ hI₂ C (by dsimp [C]; positivity) hweights
  exact hrat.trans (mul_le_mul_of_nonneg_right (uniformNewton_coefficient_bound K B hK hB4)
    (spectralNorm_nonneg _))

end SchurFormal.MatrixNewtonHFC
