module

public import Schur.GaussianPairCoordinates

/-! Row packing and left multiplication of a two-by-two matrix. Transposition
conjugates the already checked repeated-column map and preserves its determinant. -/

public section
namespace SchurFormal.Gaussian
open MeasureTheory
open scoped NNReal
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def twoMatrixPack (D : Matrix (Fin 2) (Fin 2) ℂ) :
    GaussianFourSpace :=
  WithLp.toLp 2 (WithLp.toLp 2 (D 0 0, D 0 1), WithLp.toLp 2 (D 1 0, D 1 1))

@[expose] def fourTransposeEquiv : GaussianFourSpace ≃ₗ[ℂ] GaussianFourSpace where
  toFun x := WithLp.toLp 2
    (WithLp.toLp 2 (x.ofLp.1.ofLp.1, x.ofLp.2.ofLp.1),
      WithLp.toLp 2 (x.ofLp.1.ofLp.2, x.ofLp.2.ofLp.2))
  invFun x := WithLp.toLp 2
    (WithLp.toLp 2 (x.ofLp.1.ofLp.1, x.ofLp.2.ofLp.1),
      WithLp.toLp 2 (x.ofLp.1.ofLp.2, x.ofLp.2.ofLp.2))
  left_inv _x := rfl
  right_inv _x := rfl
  map_add' _x _y := rfl
  map_smul' _c _x := rfl

theorem fourTranspose_twoMatrixPack (D : Matrix (Fin 2) (Fin 2) ℂ) :
    fourTransposeEquiv (twoMatrixPack D) = twoMatrixPack D.transpose := rfl

theorem twoMatrixPack_norm_sq (D : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖twoMatrixPack D‖ ^ 2 =
      ∑ i : Fin 2, ∑ j : Fin 2, ‖D i j‖ ^ 2 := by
  simp only [WithLp.prod_norm_sq_eq_of_L2, Fin.sum_univ_two]
  rfl

theorem pairMatrixMap_coordinates (C : Matrix (Fin 2) (Fin 2) ℂ)
    (x : GaussianPairSpace) :
    (pairMatrixMap C x).ofLp =
      (C 0 0 * x.ofLp.1 + C 0 1 * x.ofLp.2,
        C 1 0 * x.ofLp.1 + C 1 1 * x.ofLp.2) := by
  apply Prod.ext <;>
    simp [pairMatrixMap, pairCoordinateEquiv, LinearEquiv.finTwoArrow,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem fourColumnMap_twoMatrixPack (C D : Matrix (Fin 2) (Fin 2) ℂ) :
    fourColumnMap C (twoMatrixPack D) = twoMatrixPack (D * C.transpose) := by
  change WithLp.toLp 2
    (pairMatrixMap C (WithLp.toLp 2 (D 0 0, D 0 1)),
      pairMatrixMap C (WithLp.toLp 2 (D 1 0, D 1 1))) = _
  apply WithLp.ofLp_injective
  apply Prod.ext <;> apply WithLp.ofLp_injective
  all_goals
    rw [pairMatrixMap_coordinates]
    apply Prod.ext <;>
      simp [twoMatrixPack, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

@[expose] noncomputable def fourLeftMap (C : Matrix (Fin 2) (Fin 2) ℂ) :
    GaussianFourSpace →ₗ[ℂ] GaussianFourSpace :=
  fourTransposeEquiv.toLinearMap.comp
    ((fourColumnMap C).comp fourTransposeEquiv.symm.toLinearMap)

theorem fourLeftMap_det (C : Matrix (Fin 2) (Fin 2) ℂ) :
    LinearMap.det (fourLeftMap C) = C.det ^ 2 := by
  have h := LinearMap.det_conj (fourColumnMap C) fourTransposeEquiv
  simpa only [fourLeftMap, fourColumnMap_det] using h

theorem fourLeftMap_twoMatrixPack (C D : Matrix (Fin 2) (Fin 2) ℂ) :
    fourLeftMap C (twoMatrixPack D) = twoMatrixPack (C * D) := by
  change fourTransposeEquiv
    (fourColumnMap C (fourTransposeEquiv.symm (twoMatrixPack D))) = _
  have ht : fourTransposeEquiv.symm (twoMatrixPack D) =
      twoMatrixPack D.transpose := rfl
  rw [ht, fourColumnMap_twoMatrixPack, fourTranspose_twoMatrixPack]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]

theorem fourGaussian_left_image_closedBall_le
    (a : (ℂ × ℂ) × (ℂ × ℂ)) (v : ℝ≥0) (hv : v ≠ 0)
    (C : Matrix (Fin 2) (Fin 2) ℂ)
    (x : GaussianFourSpace) (r : ℝ) (hr : 0 ≤ r) :
    fourGaussian a v (fourLeftMap C '' Metric.closedBall x r) ≤
      ENNReal.ofReal (r ^ 8 * ‖C.det‖ ^ 4 / (24 * (v : ℝ) ^ 4)) := by
  have h := fourGaussian_complex_image_closedBall_le a v hv (fourLeftMap C) x r hr
  rw [fourLeftMap_det, norm_pow, ← pow_mul] at h
  exact h

#print axioms fourTranspose_twoMatrixPack
#print axioms twoMatrixPack_norm_sq
#print axioms pairMatrixMap_coordinates
#print axioms fourColumnMap_twoMatrixPack
#print axioms fourLeftMap_det
#print axioms fourLeftMap_twoMatrixPack
#print axioms fourGaussian_left_image_closedBall_le
end SchurFormal.Gaussian
