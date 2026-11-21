module

public import Schur.GaussianFibreCompression
public import Schur.GaussianMatrixPacking

/-! The inverse-target event lies in the genuine Gaussian ellipsoid of radius
eps. This derives the containment rather than assuming a Frobenius bound. -/

public section
namespace SchurFormal.Gaussian
open MeasureTheory
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def detectorMatrix (F : DetectorSpace →L[ℂ] DetectorSpace) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).symm F

theorem detectorMatrix_toEuclideanCLM (F : DetectorSpace →L[ℂ] DetectorSpace) :
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (detectorMatrix F) = F :=
  (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).apply_symm_apply F

theorem detectorMatrix_column (F : DetectorSpace →L[ℂ] DetectorSpace)
    (i j : Fin 2) :
    detectorMatrix F i j = (F (EuclideanSpace.single j 1)).ofLp i := by
  conv_rhs => rw [← detectorMatrix_toEuclideanCLM F]
  rw [Matrix.ofLp_toEuclideanCLM]
  simp [EuclideanSpace.single, Matrix.mulVec, dotProduct]

theorem detectorMatrixPack_norm_sq (F : DetectorSpace →L[ℂ] DetectorSpace) :
    ‖twoMatrixPack (detectorMatrix F)‖ ^ 2 =
      ∑ j : Fin 2, ‖F (EuclideanSpace.single j 1)‖ ^ 2 := by
  rw [twoMatrixPack_norm_sq, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j hj
  rw [EuclideanSpace.norm_sq_eq]
  simp_rw [detectorMatrix_column]

theorem inverse_conorm_two_matrix_image {n : ℕ}
    (M : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (U Q : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (C D : DetectorSpace ≃L[ℂ] DetectorSpace)
    (hinv : ∀ v, M.symm (U v) = Q (D.symm v))
    (eps : ℝ) (heps : 0 ≤ eps)
    (hconorm : ∀ v, Real.sqrt 2 * ‖v‖ ≤ eps * ‖M.symm (U (C v))‖) :
    twoMatrixPack (detectorMatrix D.toContinuousLinearMap) ∈
      fourLeftMap (detectorMatrix C.toContinuousLinearMap) ''
        Metric.closedBall (0 : GaussianFourSpace) eps := by
  let F := C.symm.toContinuousLinearMap.comp D.toContinuousLinearMap
  let N := detectorMatrix F
  have hsq : ‖twoMatrixPack N‖ ^ 2 ≤ eps ^ 2 := by
    rw [detectorMatrixPack_norm_sq]
    exact inverse_conorm_compression_column_sum M U Q C D hinv eps heps hconorm
  have hn : ‖twoMatrixPack N‖ ≤ eps := (sq_le_sq₀ (norm_nonneg _) heps).mp hsq
  refine ⟨twoMatrixPack N, ?_, ?_⟩
  · simpa only [Metric.mem_closedBall, dist_zero_right] using hn
  · rw [fourLeftMap_twoMatrixPack]
    congr 1
    apply (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)).injective
    rw [map_mul]
    change (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (detectorMatrix C.toContinuousLinearMap)) *
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (detectorMatrix F)) =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        (detectorMatrix D.toContinuousLinearMap)
    rw [detectorMatrix_toEuclideanCLM, detectorMatrix_toEuclideanCLM,
      detectorMatrix_toEuclideanCLM]
    apply ContinuousLinearMap.ext
    intro v
    change C (C.symm (D v)) = D v
    rw [C.apply_symm_apply]

#print axioms detectorMatrix_toEuclideanCLM
#print axioms detectorMatrix_column
#print axioms detectorMatrixPack_norm_sq
#print axioms inverse_conorm_two_matrix_image
end SchurFormal.Gaussian
