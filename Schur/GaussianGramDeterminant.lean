module

public import Schur.GaussianGramMoment
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! The real Gram area is the determinant of the literal two-column Gram
matrix. The exact Gaussian moment is transported to actual target arrays. -/

public section
namespace SchurFormal.Gaussian
open MeasureTheory
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def twoColumnGram {n : ℕ}
    (cols : Fin 2 → EuclideanSpace ℂ (Fin n)) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => inner ℂ (cols i) (cols j)

theorem gaussianGramArea_isometry {n m : ℕ}
    (U : EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m))
    (x y : EuclideanSpace ℂ (Fin n)) :
    gaussianGramArea (U x) (U y) = gaussianGramArea x y := by
  simp only [gaussianGramArea, U.norm_map, U.inner_map_map]

theorem twoColumnGram_det {n : ℕ}
    (cols : Fin 2 → EuclideanSpace ℂ (Fin n)) :
    (twoColumnGram cols).det = (gaussianGramArea (cols 0) (cols 1) : ℂ) := by
  rw [Matrix.det_fin_two]
  change inner ℂ (cols 0) (cols 0) * inner ℂ (cols 1) (cols 1) -
    inner ℂ (cols 0) (cols 1) * inner ℂ (cols 1) (cols 0) = _
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K,
    ← inner_conj_symm (cols 1) (cols 0), Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  unfold gaussianGramArea
  push_cast
  rfl

theorem twoColumnGram_det_norm_sq {n : ℕ}
    (cols : Fin 2 → EuclideanSpace ℂ (Fin n)) :
    ‖(twoColumnGram cols).det‖ ^ 2 = gaussianGramArea (cols 0) (cols 1) ^ 2 := by
  rw [twoColumnGram_det, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem properGaussian_two_columns_gram_square_moment (n : ℕ) :
    ∫⁻ cols : Fin 2 → EuclideanSpace ℂ (Fin n),
      ENNReal.ofReal (gaussianGramArea (cols 0) (cols 1) ^ 2)
      ∂Measure.pi (fun _ : Fin 2 => properVectorGaussian n) =
        ENNReal.ofReal ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1)) := by
  have h := (measurePreserving_finTwoArrow (properVectorGaussian n)).lintegral_comp
    (by fun_prop : Measurable
      (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) =>
        ENNReal.ofReal (gaussianGramArea p.1 p.2 ^ 2)))
  calc
    _ = ∫⁻ p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n),
        ENNReal.ofReal (gaussianGramArea p.1 p.2 ^ 2)
        ∂(properVectorGaussian n).prod (properVectorGaussian n) := h
    _ = _ := properGaussian_gramArea_square_moment n

theorem properGaussian_targetGram_det_square_moment (n : ℕ) :
    ∫⁻ cols : Fin 2 → EuclideanSpace ℂ (Fin n),
      ENNReal.ofReal (‖(twoColumnGram cols).det‖ ^ 2)
      ∂Measure.pi (fun _ : Fin 2 => properVectorGaussian n) =
        ENNReal.ofReal ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1)) := by
  simp_rw [twoColumnGram_det_norm_sq]
  exact properGaussian_two_columns_gram_square_moment n

theorem properGaussian_targetGram_det_square_moment_le (n : ℕ) :
    ∫⁻ cols : Fin 2 → EuclideanSpace ℂ (Fin n),
      ENNReal.ofReal (‖(twoColumnGram cols).det‖ ^ 2)
      ∂Measure.pi (fun _ : Fin 2 => properVectorGaussian n) ≤
        ENNReal.ofReal ((n : ℝ) ^ 4) := by
  rw [properGaussian_targetGram_det_square_moment]
  apply ENNReal.ofReal_mono
  nlinarith [sq_nonneg (n : ℝ)]

#print axioms gaussianGramArea_isometry
#print axioms twoColumnGram_det
#print axioms twoColumnGram_det_norm_sq
#print axioms properGaussian_two_columns_gram_square_moment
#print axioms properGaussian_targetGram_det_square_moment
#print axioms properGaussian_targetGram_det_square_moment_le
end SchurFormal.Gaussian
