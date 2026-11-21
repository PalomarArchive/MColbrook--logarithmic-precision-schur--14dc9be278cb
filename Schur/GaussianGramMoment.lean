module

public import Schur.GaussianVectorMoments
public import Schur.GaussianGramGeometry

/-! The exact squared Gram-area moment of two independent proper Gaussian
columns. Conditional rotations require no measurable choice of frames. -/

public section
namespace SchurFormal.Gaussian
open MeasureTheory
set_option backward.isDefEq.respectTransparency false

@[fun_prop] theorem continuous_gaussianGramArea (n : ℕ) :
    Continuous (fun p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n) =>
      gaussianGramArea p.1 p.2) := by
  unfold gaussianGramArea
  fun_prop

theorem properGaussian_rotated_tail_law {m : ℕ}
    (U : EuclideanSpace ℂ (Fin (m + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (m + 1))) :
    (properVectorGaussian (m + 1)).map
      (fun y => (gaussianTailIsometry m).toContinuousLinearMap.adjoint (U y)) =
        properVectorGaussian m := by
  calc
    _ = ((properVectorGaussian (m + 1)).map U).map
        (gaussianTailIsometry m).toContinuousLinearMap.adjoint := by
      rw [Measure.map_map
        (gaussianTailIsometry m).toContinuousLinearMap.adjoint.continuous.measurable
        U.continuous.measurable]
      rfl
    _ = _ := by
      rw [properVectorGaussian_map_unitary,
        properVectorGaussian_map_adjoint_isometry]

theorem properGaussian_gramArea_fibre {m : ℕ}
    (x : EuclideanSpace ℂ (Fin (m + 1))) :
    ∫⁻ y : EuclideanSpace ℂ (Fin (m + 1)),
      ENNReal.ofReal (gaussianGramArea x y ^ 2) ∂properVectorGaussian (m + 1) =
        ENNReal.ofReal (‖x‖ ^ 4 * (m : ℝ) * (m + 1)) := by
  by_cases hx : x = 0
  · simp [hx, gaussianGramArea]
  · obtain ⟨U, hUx⟩ := gaussian_unitary_frame_exists x hx
    let T := fun y => (gaussianTailIsometry m).toContinuousLinearMap.adjoint (U y)
    have hT : Measurable T := by dsimp [T]; fun_prop
    have heq (y : EuclideanSpace ℂ (Fin (m + 1))) :
        ENNReal.ofReal (gaussianGramArea x y ^ 2) =
          ENNReal.ofReal (‖x‖ ^ 4) * ENNReal.ofReal (‖T y‖ ^ 4) := by
      rw [gaussianGramArea_rotated x y U hUx, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [T]
      ring
    simp_rw [heq]
    rw [lintegral_const_mul _ (by fun_prop)]
    have hint :
        (∫⁻ y : EuclideanSpace ℂ (Fin (m + 1)),
          ENNReal.ofReal (‖T y‖ ^ 4) ∂properVectorGaussian (m + 1)) =
            ENNReal.ofReal ((m : ℝ) * (m + 1)) := by
      calc
        _ = ∫⁻ z : EuclideanSpace ℂ (Fin m), ENNReal.ofReal (‖z‖ ^ 4)
            ∂(properVectorGaussian (m + 1)).map T :=
          (lintegral_map (by fun_prop) hT).symm
        _ = _ := by
          rw [properGaussian_rotated_tail_law, properGaussian_vector_fourth_moment]
    rw [hint, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring

theorem properGaussian_gramArea_square_moment (n : ℕ) :
    ∫⁻ p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n),
      ENNReal.ofReal (gaussianGramArea p.1 p.2 ^ 2)
      ∂(properVectorGaussian n).prod (properVectorGaussian n) =
        ENNReal.ofReal ((n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1)) := by
  cases n with
  | zero =>
    have hz (x : EuclideanSpace ℂ (Fin 0)) : x = 0 := Subsingleton.elim _ _
    have heq (p : EuclideanSpace ℂ (Fin 0) × EuclideanSpace ℂ (Fin 0)) :
        ENNReal.ofReal (gaussianGramArea p.1 p.2 ^ 2) = 0 := by
      simp [hz p.1, gaussianGramArea]
    simp_rw [heq]
    norm_num
  | succ m =>
    rw [lintegral_prod _ (by fun_prop)]
    simp_rw [properGaussian_gramArea_fibre]
    have heq (x : EuclideanSpace ℂ (Fin (m + 1))) :
        ENNReal.ofReal (‖x‖ ^ 4 * (m : ℝ) * (m + 1)) =
          ENNReal.ofReal ((m : ℝ) * (m + 1)) * ENNReal.ofReal (‖x‖ ^ 4) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
    simp_rw [heq]
    rw [lintegral_const_mul _ (by fun_prop), properGaussian_vector_fourth_moment,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    ring

theorem properGaussian_gramArea_square_moment_le (n : ℕ) :
    ∫⁻ p : EuclideanSpace ℂ (Fin n) × EuclideanSpace ℂ (Fin n),
      ENNReal.ofReal (gaussianGramArea p.1 p.2 ^ 2)
      ∂(properVectorGaussian n).prod (properVectorGaussian n) ≤
        ENNReal.ofReal ((n : ℝ) ^ 4) := by
  rw [properGaussian_gramArea_square_moment]
  apply ENNReal.ofReal_mono
  nlinarith [sq_nonneg (n : ℝ)]

#print axioms continuous_gaussianGramArea
#print axioms properGaussian_rotated_tail_law
#print axioms properGaussian_gramArea_fibre
#print axioms properGaussian_gramArea_square_moment
#print axioms properGaussian_gramArea_square_moment_le
end SchurFormal.Gaussian
