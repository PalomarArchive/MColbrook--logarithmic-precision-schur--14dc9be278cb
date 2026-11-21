module

public import Schur.MatrixNewton
public import Schur.ResolventPerturbation

/-! Imaginary-axis resolvent estimates for the rational Newton proof.
These bounds do not assume that a nearby matrix is diagonalizable. -/

public section

open scoped Matrix.Norms.L2Operator Ring

namespace SchurFormal.MatrixNewton

theorem scalar_imaginary_resolvent_decay (B t : ℝ) (μ : ℂ) (hB : 4 ≤ B)
    (hμNorm : ‖μ‖ ≤ B) (hμRe : B⁻¹ ≤ |μ.re|) :
    ‖(((t : ℂ) * Complex.I) - μ)⁻¹‖ ≤ B ∧
      ‖(((t : ℂ) * Complex.I) - μ)⁻¹‖ ≤ 4 * B ^ 2 / (1 + |t|) := by
  have hB0 : 0 < B := by linarith
  let d := ‖((t : ℂ) * Complex.I) - μ‖
  have hd : B⁻¹ ≤ d := by
    have ht := Complex.abs_re_le_norm (((t : ℂ) * Complex.I) - μ)
    have he : |(((t : ℂ) * Complex.I) - μ).re| = |μ.re| := by simp
    rw [he] at ht
    exact hμRe.trans ht
  have hd0 : 0 < d := lt_of_lt_of_le (inv_pos.mpr hB0) hd
  have hdim : |t - μ.im| ≤ d := by
    simpa only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero,
      add_zero] using (Complex.abs_im_le_norm (((t : ℂ) * Complex.I) - μ))
  have ht : |t| ≤ d + B := by
    have hs := norm_add_le (t - μ.im) μ.im
    simp only [sub_add_cancel, Real.norm_eq_abs] at hs
    have hm := (Complex.abs_im_le_norm μ).trans hμNorm
    linarith
  have hone : 1 ≤ B * d := by
    have hs := mul_le_mul_of_nonneg_left hd hB0.le
    simpa only [mul_inv_cancel₀ (ne_of_gt hB0)] using hs
  have hcoef : B ^ 2 + B + 1 ≤ 4 * B ^ 2 := by nlinarith
  have hBd : B ≤ B ^ 2 * d := by
    have hs := mul_le_mul_of_nonneg_left hone hB0.le
    nlinarith
  have hden : 1 + |t| ≤ 4 * B ^ 2 * d := by
    have hs := mul_le_mul_of_nonneg_right hcoef hd0.le
    nlinarith
  have hinv := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num)
    (inv_pos.mpr hB0) hd
  constructor
  · simpa only [one_div, inv_inv, norm_inv] using hinv
  · change ‖(((t : ℂ) * Complex.I) - μ)⁻¹‖ ≤ _
    rw [norm_inv, ← one_div]
    exact (div_le_div_iff₀ hd0 (by positivity : 0 < 1 + |t|)).mpr (by simpa using hden)

/-- A global inverse bound controls the Neumann radius, while a sharper
pointwise bound controls the resulting inverse norm. -/
theorem matrixNearbyInverseTwoBounds {n : ℕ} (hn : 0 < n)
    (X W : Matrix (Fin n) (Fin n) ℂ) (S R : ℝ) (hS : 0 < S)
    (hX : IsUnit X) (hXiS : spectralNorm X⁻¹ ≤ S)
    (hXiR : spectralNorm X⁻¹ ≤ R)
    (hWX : spectralNorm (W - X) ≤ 1 / (2 * S)) :
    IsUnit W ∧ spectralNorm W⁻¹ ≤ 2 * R := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp only [spectralNorm_eq_l2_opNorm] at hXiS hXiR hWX ⊢
  let E := -(X⁻¹ * (W - X))
  have hEnorm : ‖E‖ ≤ (1 / 2 : ℝ) := by
    calc
      ‖E‖ = ‖X⁻¹ * (W - X)‖ := norm_neg _
      _ ≤ ‖X⁻¹‖ * ‖W - X‖ := norm_mul_le _ _
      _ ≤ S * (1 / (2 * S)) :=
        mul_le_mul hXiS hWX (norm_nonneg _) hS.le
      _ = 1 / 2 := by field_simp
  obtain ⟨hEunit, hEi⟩ := neumann_inverse_half E hEnorm
  have hXXi : X * X⁻¹ = 1 := X.mul_nonsing_inv (X.isUnit_iff_isUnit_det.mp hX)
  have hfactor : X * (1 - E) = W := by
    dsimp [E]
    rw [sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, hXXi, one_mul]
    abel
  refine ⟨hfactor ▸ hX.mul hEunit, ?_⟩
  rw [← hfactor, Matrix.mul_inv_rev]
  calc
    ‖(1 - E)⁻¹ * X⁻¹‖ ≤ ‖(1 - E)⁻¹‖ * ‖X⁻¹‖ := norm_mul_le _ _
    _ ≤ 2 * R := by
      rw [Matrix.nonsing_inv_eq_ringInverse]
      exact mul_le_mul hEi hXiR (norm_nonneg _) (by norm_num)

theorem matrixNewton_imaginary_reference_resolvent {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (R0 a K : ℝ)
    (hR : 1 ≤ R0) (ha : 0 < a) (ha1 : a ≤ 1)
    (hlamNorm : ∀ i, ‖lam i‖ ≤ R0) (hlamRe : ∀ i, a ≤ |(lam i).re|)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ K)
    (j : ℕ) (t : ℝ) :
    IsUnit (((t : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) -
      (matrixNewton^[j]) (similarDiagonal V lam)) ∧
      spectralNorm ((((t : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        (matrixNewton^[j]) (similarDiagonal V lam))⁻¹) ≤ K * scalarOrbitBound R0 a ∧
      spectralNorm ((((t : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        (matrixNewton^[j]) (similarDiagonal V lam))⁻¹) ≤
        4 * K * (scalarOrbitBound R0 a) ^ 2 / (1 + |t|) := by
  let B := scalarOrbitBound R0 a
  have hB : 0 < B := scalarOrbitBound_pos R0 a hR ha
  have hB4 : 4 ≤ B := scalarOrbitBound_ge_four R0 a hR ha ha1
  have hscalar (i : Fin n) := scalar_imaginary_resolvent_decay B t
    ((scalarNewton^[j]) (lam i)) hB4
    (scalarOrbit (lam i) R0 a hR ha ha1 (hlamNorm i) (hlamRe i) j).2.1
    (scalarOrbit (lam i) R0 a hR ha ha1 (hlamNorm i) (hlamRe i) j).2.2
  have hnz : ∀ i, ((t : ℂ) * Complex.I) - (scalarNewton^[j]) (lam i) ≠ 0 := by
    intro i hi
    have ht := (scalarOrbit (lam i) R0 a hR ha ha1 (hlamNorm i) (hlamRe i) j).2.2
    have he : ((scalarNewton^[j]) (lam i)).re = 0 := by
      have hh := congrArg Complex.re (sub_eq_zero.mp hi)
      simpa using hh.symm
    rw [he, abs_zero] at ht
    have hp : 0 < B⁻¹ := inv_pos.mpr hB
    linarith
  rw [matrixNewton_iterate_diagonalization V lam R0 a hR ha ha1 hlamNorm hlamRe j,
    similarDiagonal_scalar_sub]
  refine ⟨similarDiagonal_isUnit V _ hnz, ?_⟩
  rw [similarDiagonal_inv V _ hnz]
  constructor
  · exact spectralNorm_similarDiagonal_le V _ K B hB.le hV (fun i => (hscalar i).1)
  · have ht := spectralNorm_similarDiagonal_le V _ K (4 * B ^ 2 / (1 + |t|))
      (by positivity) hV (fun i => (hscalar i).2)
    convert ht using 1 <;> ring

theorem matrixNewton_imaginary_nearby_resolvent {n : ℕ} (hn : 0 < n)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (R0 a K : ℝ)
    (hR : 1 ≤ R0) (ha : 0 < a) (ha1 : a ≤ 1) (hK : 1 ≤ K)
    (hlamNorm : ∀ i, ‖lam i‖ ≤ R0) (hlamRe : ∀ i, a ≤ |(lam i).re|)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ K)
    (j : ℕ) (W : Matrix (Fin n) (Fin n) ℂ)
    (hW : spectralNorm (W - (matrixNewton^[j]) (similarDiagonal V lam)) ≤
      1 / (4 * K * scalarOrbitBound R0 a)) (t : ℝ) :
    IsUnit (((t : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) - W) ∧
      spectralNorm ((((t : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) - W)⁻¹) ≤
        8 * K * (scalarOrbitBound R0 a) ^ 2 / (1 + |t|) := by
  let B := scalarOrbitBound R0 a
  let Xj := (matrixNewton^[j]) (similarDiagonal V lam)
  let z := (t : ℂ) * Complex.I
  have hB : 0 < B := scalarOrbitBound_pos R0 a hR ha
  have hK0 : 0 < K := by linarith
  obtain ⟨hu, hg, hd⟩ := matrixNewton_imaginary_reference_resolvent V lam R0 a K
    hR ha ha1 hlamNorm hlamRe hV j t
  have hsub : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - W) - (z • 1 - Xj) =
      -(W - Xj) := by abel
  have hsmall : spectralNorm ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - W) -
      (z • 1 - Xj)) ≤ 1 / (2 * (K * B)) := by
    rw [hsub, spectralNorm_eq_l2_opNorm, norm_neg, ← spectralNorm_eq_l2_opNorm]
    refine hW.trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by nlinarith : 2 * (K * B) ≤ 4 * K * B)
  obtain ⟨huW, hdW⟩ := matrixNearbyInverseTwoBounds hn (z • 1 - Xj) (z • 1 - W)
    (K * B) (4 * K * B ^ 2 / (1 + |t|)) (by positivity) hu hg hd hsmall
  exact ⟨huW, by convert hdW using 1 <;> ring⟩

/-- The weight of each imaginary-axis pole cancels the resolvent decay.
This estimate is independent of the number and locations of such poles. -/
theorem matrixNewton_weighted_imaginary_resolvent_difference {n : ℕ} (hn : 0 < n)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (R0 a K : ℝ)
    (hR : 1 ≤ R0) (ha : 0 < a) (ha1 : a ≤ 1) (hK : 1 ≤ K)
    (hlamNorm : ∀ i, ‖lam i‖ ≤ R0) (hlamRe : ∀ i, a ≤ |(lam i).re|)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ K)
    (j : ℕ) (W₁ W₂ : Matrix (Fin n) (Fin n) ℂ)
    (hW₁ : spectralNorm (W₁ - (matrixNewton^[j]) (similarDiagonal V lam)) ≤
      1 / (4 * K * scalarOrbitBound R0 a))
    (hW₂ : spectralNorm (W₂ - (matrixNewton^[j]) (similarDiagonal V lam)) ≤
      1 / (4 * K * scalarOrbitBound R0 a)) (t : ℝ) :
    (1 + t ^ 2) * spectralNorm
      (((((t : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) - W₁)⁻¹) -
       ((((t : ℂ) * Complex.I) • (1 : Matrix (Fin n) (Fin n) ℂ) - W₂)⁻¹)) ≤
        64 * K ^ 2 * (scalarOrbitBound R0 a) ^ 4 * spectralNorm (W₁ - W₂) := by
  let B := scalarOrbitBound R0 a
  let z := (t : ℂ) * Complex.I
  let R := 8 * K * B ^ 2 / (1 + |t|)
  have hB : 0 < B := scalarOrbitBound_pos R0 a hR ha
  have hden : 0 < 1 + |t| := by positivity
  have hweight : 0 ≤ 1 + t ^ 2 := by positivity
  have hw : 1 + t ^ 2 ≤ (1 + |t|) ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  obtain ⟨hu₁, hd₁⟩ := matrixNewton_imaginary_nearby_resolvent hn V lam R0 a K
    hR ha ha1 hK hlamNorm hlamRe hV j W₁ hW₁ t
  obtain ⟨hu₂, hd₂⟩ := matrixNewton_imaginary_nearby_resolvent hn V lam R0 a K
    hR ha ha1 hK hlamNorm hlamRe hV j W₂ hW₂ t
  have hsub : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - W₁) - (z • 1 - W₂) =
      -(W₁ - W₂) := by abel
  have hd := matrixInverseDifferenceBound (z • 1 - W₁) (z • 1 - W₂) R R
    hu₁ hu₂ hd₁ hd₂
  rw [hsub, spectralNorm_eq_l2_opNorm (-(W₁ - W₂)), norm_neg,
    ← spectralNorm_eq_l2_opNorm] at hd
  have hc : (1 + t ^ 2) * (R * R) ≤ 64 * K ^ 2 * B ^ 4 := by
    calc
      _ = (64 * K ^ 2 * B ^ 4) * (1 + t ^ 2) / (1 + |t|) ^ 2 := by
        dsimp [R]
        field_simp
        <;> ring
      _ ≤ 64 * K ^ 2 * B ^ 4 := by
        apply (div_le_iff₀ (sq_pos_of_pos hden)).mpr
        exact mul_le_mul_of_nonneg_left hw (by positivity)
  calc
    _ ≤ (1 + t ^ 2) * (R * R * spectralNorm (W₁ - W₂)) :=
      mul_le_mul_of_nonneg_left hd hweight
    _ = ((1 + t ^ 2) * (R * R)) * spectralNorm (W₁ - W₂) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (spectralNorm_nonneg _)

end SchurFormal.MatrixNewton
