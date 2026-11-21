module

public import Schur.GaussianFourDensity
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Complex-to-real Jacobians and the exact determinant factor for applying a
two-by-two complex matrix independently to two columns. -/

public section
open MeasureTheory
open scoped NNReal
namespace SchurFormal.Gaussian
set_option backward.isDefEq.respectTransparency false

@[expose] def pairCoordinateEquiv : GaussianPairSpace ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  (WithLp.linearEquiv 2 ℂ (ℂ × ℂ)).trans (LinearEquiv.finTwoArrow ℂ ℂ).symm

@[expose] noncomputable def pairMatrixMap (C : Matrix (Fin 2) (Fin 2) ℂ) :
    GaussianPairSpace →ₗ[ℂ] GaussianPairSpace :=
  pairCoordinateEquiv.symm.toLinearMap.comp
    ((Matrix.toLin' C).comp pairCoordinateEquiv.toLinearMap)

theorem pairMatrixMap_det (C : Matrix (Fin 2) (Fin 2) ℂ) :
    LinearMap.det (pairMatrixMap C) = C.det := by
  have h := LinearMap.det_conj (Matrix.toLin' C) pairCoordinateEquiv.symm
  simpa only [pairMatrixMap, LinearEquiv.symm_symm, LinearMap.det_toLin'] using h

@[expose] noncomputable def fourColumnMap (C : Matrix (Fin 2) (Fin 2) ℂ) :
    GaussianFourSpace →ₗ[ℂ] GaussianFourSpace :=
  (WithLp.linearEquiv 2 ℂ (GaussianPairSpace × GaussianPairSpace)).symm.toLinearMap.comp
    (((pairMatrixMap C).prodMap (pairMatrixMap C)).comp
      (WithLp.linearEquiv 2 ℂ (GaussianPairSpace × GaussianPairSpace)).toLinearMap)

theorem fourColumnMap_det (C : Matrix (Fin 2) (Fin 2) ℂ) :
    LinearMap.det (fourColumnMap C) = C.det ^ 2 := by
  have h := LinearMap.det_conj ((pairMatrixMap C).prodMap (pairMatrixMap C))
    (WithLp.linearEquiv 2 ℂ (GaussianPairSpace × GaussianPairSpace)).symm
  simpa only [fourColumnMap, LinearEquiv.symm_symm, LinearMap.det_prodMap,
    pairMatrixMap_det, pow_two] using h

theorem complexMap_real_det (T : GaussianFourSpace →ₗ[ℂ] GaussianFourSpace) :
    LinearMap.det (T.restrictScalars ℝ) = ‖LinearMap.det T‖ ^ 2 := by
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_eq]
  exact Complex.normSq_eq_norm_sq _

theorem complex_linear_image_closedBall_volume
    (T : GaussianFourSpace →ₗ[ℂ] GaussianFourSpace) (x : GaussianFourSpace) (r : ℝ) :
    volume (T '' Metric.closedBall x r) =
      ENNReal.ofReal (‖LinearMap.det T‖ ^ 2) *
        (ENNReal.ofReal r ^ 8 * ENNReal.ofReal (Real.pi ^ 4 / 24)) := by
  change volume ((T.restrictScalars ℝ) '' Metric.closedBall x r) = _
  rw [Measure.addHaar_image_linearMap, complexMap_real_det,
    abs_of_nonneg (sq_nonneg _), gaussianFour_closedBall_volume]

theorem fourGaussian_complex_image_closedBall_le
    (a : (ℂ × ℂ) × (ℂ × ℂ)) (v : ℝ≥0) (hv : v ≠ 0)
    (T : GaussianFourSpace →ₗ[ℂ] GaussianFourSpace)
    (x : GaussianFourSpace) (r : ℝ) (hr : 0 ≤ r) :
    fourGaussian a v (T '' Metric.closedBall x r) ≤
      ENNReal.ofReal (r ^ 8 * ‖LinearMap.det T‖ ^ 2 / (24 * (v : ℝ) ^ 4)) := by
  have h := fourGaussian_le_peak_volume a v hv (T '' Metric.closedBall x r)
  change fourGaussian a v (T '' Metric.closedBall x r) ≤
    ENNReal.ofReal ((Real.pi * (v : ℝ))⁻¹) ^ 4 *
      volume (T '' Metric.closedBall x r) at h
  rw [complex_linear_image_closedBall_volume] at h
  have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hc :
      ENNReal.ofReal ((Real.pi * (v : ℝ))⁻¹) ^ 4 *
        (ENNReal.ofReal (‖LinearMap.det T‖ ^ 2) *
          (ENNReal.ofReal r ^ 8 * ENNReal.ofReal (Real.pi ^ 4 / 24))) =
        ENNReal.ofReal (r ^ 8 * ‖LinearMap.det T‖ ^ 2 / (24 * (v : ℝ) ^ 4)) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hr,
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rwa [hc] at h

theorem fourGaussian_column_image_closedBall_le
    (a : (ℂ × ℂ) × (ℂ × ℂ)) (v : ℝ≥0) (hv : v ≠ 0)
    (C : Matrix (Fin 2) (Fin 2) ℂ)
    (x : GaussianFourSpace) (r : ℝ) (hr : 0 ≤ r) :
    fourGaussian a v (fourColumnMap C '' Metric.closedBall x r) ≤
      ENNReal.ofReal (r ^ 8 * ‖C.det‖ ^ 4 / (24 * (v : ℝ) ^ 4)) := by
  have h := fourGaussian_complex_image_closedBall_le a v hv (fourColumnMap C) x r hr
  rw [fourColumnMap_det, norm_pow, ← pow_mul] at h
  exact h

#print axioms pairMatrixMap_det
#print axioms fourColumnMap_det
#print axioms complexMap_real_det
#print axioms complex_linear_image_closedBall_volume
#print axioms fourGaussian_complex_image_closedBall_le
#print axioms fourGaussian_column_image_closedBall_le
end SchurFormal.Gaussian
