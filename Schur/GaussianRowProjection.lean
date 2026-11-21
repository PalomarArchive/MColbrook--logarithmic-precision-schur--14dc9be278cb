module

public import Schur.GaussianAffineCoordinates
public import Schur.GaussianMatrix

/-! Actual joint Gaussian laws for bilinear row projections. Complex
conjugation converts row-dot-product coordinates to an adjoint isometry. -/

public section
namespace SchurFormal.Gaussian
open MeasureTheory
set_option backward.isDefEq.respectTransparency false

theorem conjugateVector_add {n : ℕ} (x y : EuclideanSpace ℂ (Fin n)) :
    conjugateVector (x + y) = conjugateVector x + conjugateVector y := by
  apply WithLp.ofLp_injective
  funext i
  simp [conjugateVector]

theorem conjugateVector_smul {n : ℕ} (c : ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    conjugateVector (c • x) = star c • conjugateVector x := by
  apply WithLp.ofLp_injective
  funext i
  simp [conjugateVector]

theorem conjugateVector_involutive {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) :
    conjugateVector (conjugateVector x) = x := by
  apply WithLp.ofLp_injective
  funext i
  simp [conjugateVector]

@[expose] noncomputable def conjugateIsometry {n m : ℕ}
    (Q : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) where
  toFun x := conjugateVector (Q (conjugateVector x))
  map_add' x y := by
    rw [conjugateVector_add, map_add, conjugateVector_add]
  map_smul' c x := by
    rw [conjugateVector_smul, map_smul, conjugateVector_smul, star_star]
    rfl
  norm_map' x := by
    change ‖conjugateVector (Q (conjugateVector x))‖ = ‖x‖
    rw [norm_conjugateVector, Q.norm_map, norm_conjugateVector]

@[expose] noncomputable def gaussianRowProjection {n m : ℕ}
    (Q : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  (conjugateIsometry Q).toContinuousLinearMap.adjoint

theorem gaussianRowProjection_coordinate {n m : ℕ}
    (Q : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (x : EuclideanSpace ℂ (Fin n)) (j : Fin m) :
    (gaussianRowProjection Q x).ofLp j =
      ∑ k : Fin n, x.ofLp k * (Q (EuclideanSpace.single j 1)).ofLp k := by
  have hj : inner ℂ (EuclideanSpace.single j 1) (gaussianRowProjection Q x) =
      (gaussianRowProjection Q x).ofLp j := by
    rw [EuclideanSpace.inner_single_left]
    simp
  rw [← hj]
  unfold gaussianRowProjection
  rw [ContinuousLinearMap.adjoint_inner_right]
  have hsingle : conjugateVector (EuclideanSpace.single j 1) =
      (EuclideanSpace.single j 1 : EuclideanSpace ℂ (Fin m)) := by
    apply WithLp.ofLp_injective
    funext i
    simp [conjugateVector, EuclideanSpace.single]
  change inner ℂ (conjugateVector (Q (conjugateVector (EuclideanSpace.single j 1)))) x = _
  rw [hsingle, PiLp.inner_apply]
  simp [conjugateVector, RCLike.inner_apply]

theorem properGaussian_rowProjection_law {n m : ℕ}
    (Q : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    (properVectorGaussian n).map (gaussianRowProjection Q) = properVectorGaussian m :=
  properVectorGaussian_map_adjoint_isometry (conjugateIsometry Q)

theorem properGaussian_twoRows_projection_law {n m : ℕ}
    (Q : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    (Measure.pi (fun _ : Fin 2 => properVectorGaussian n)).map
      (fun rows i => gaussianRowProjection Q (rows i)) =
        Measure.pi (fun _ : Fin 2 => properVectorGaussian m) := by
  have h := Measure.pi_map_pi
    (μ := fun _ : Fin 2 => properVectorGaussian n)
    (f := fun _ : Fin 2 => gaussianRowProjection Q)
    (fun _ => (gaussianRowProjection Q).continuous.measurable.aemeasurable)
  simpa only [properGaussian_rowProjection_law] using h

theorem properGaussian_projected_affine_rows_pack_law {n : ℕ}
    (Q : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (b : GaussianFourSpace) (sigma : ℝ) :
    (Measure.pi (fun _ : Fin 2 => properVectorGaussian n)).map
      (fun rows => b + (sigma : ℂ) •
        packTwoColumns (fun i => gaussianRowProjection Q (rows i))) =
      fourGaussian (fourMeanCoordinates b) (NNReal.mk (sigma ^ 2) (sq_nonneg sigma)) := by
  have hp : Measurable (fun rows : Fin 2 → EuclideanSpace ℂ (Fin n) =>
      fun i : Fin 2 => gaussianRowProjection Q (rows i)) := by fun_prop
  have ha : Measurable (fun cols : Fin 2 → DetectorSpace =>
      b + (sigma : ℂ) • packTwoColumns cols) := by
    unfold packTwoColumns
    fun_prop
  calc
    _ = ((Measure.pi (fun _ : Fin 2 => properVectorGaussian n)).map
        (fun rows i => gaussianRowProjection Q (rows i))).map
          (fun cols => b + (sigma : ℂ) • packTwoColumns cols) := by
      rw [Measure.map_map ha hp]
      rfl
    _ = _ := by
      rw [properGaussian_twoRows_projection_law,
        properGaussian_affine_two_columns_pack_law]

#print axioms conjugateVector_add
#print axioms conjugateVector_smul
#print axioms conjugateVector_involutive
#print axioms gaussianRowProjection_coordinate
#print axioms properGaussian_rowProjection_law
#print axioms properGaussian_twoRows_projection_law
#print axioms properGaussian_projected_affine_rows_pack_law
end SchurFormal.Gaussian
