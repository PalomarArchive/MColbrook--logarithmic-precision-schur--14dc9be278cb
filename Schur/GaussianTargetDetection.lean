module

public import Schur.GaussianDetector

/-! Detection of a small two-dimensional left image by actual independent
Gaussian targets. No eigenvector selector or singular-value probability is assumed. -/

public section
namespace SchurFormal.Gaussian
open MeasureTheory
set_option backward.isDefEq.respectTransparency false

@[expose] def twoTargetImage {n : ℕ}
    (cols : Fin 2 → EuclideanSpace ℂ (Fin n)) (v : DetectorSpace) :
    EuclideanSpace ℂ (Fin n) := ∑ j : Fin 2, v.ofLp j • cols j

theorem properGaussian_target_projection_law {n : ℕ}
    (U : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    (Measure.pi (fun _ : Fin 2 => properVectorGaussian n)).map
      (fun cols j => U.toContinuousLinearMap.adjoint (cols j)) =
        Measure.pi (fun _ : Fin 2 => properVectorGaussian 2) := by
  have h := Measure.pi_map_pi
    (μ := fun _ : Fin 2 => properVectorGaussian n)
    (f := fun _ : Fin 2 => U.toContinuousLinearMap.adjoint)
    (fun _ => U.toContinuousLinearMap.adjoint.continuous.measurable.aemeasurable)
  simpa only [properVectorGaussian_map_adjoint_isometry] using h

theorem adjoint_projection_inverse_bound {n : ℕ}
    (M : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (U : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (eps : ℝ) (hres : ‖M.toContinuousLinearMap.adjoint.comp U.toContinuousLinearMap‖ ≤ eps)
    (x : EuclideanSpace ℂ (Fin n)) :
    ‖U.toContinuousLinearMap.adjoint x‖ ≤ eps * ‖M.symm x‖ := by
  let B := M.toContinuousLinearMap.adjoint.comp U.toContinuousLinearMap
  have hid : B.adjoint (M.symm x) = U.toContinuousLinearMap.adjoint x := by
    dsimp [B]
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]
    change U.toContinuousLinearMap.adjoint (M (M.symm x)) = _
    rw [M.apply_symm_apply]
  calc
    _ = ‖B.adjoint (M.symm x)‖ := congrArg norm hid.symm
    _ ≤ ‖B.adjoint‖ * ‖M.symm x‖ := B.adjoint.le_opNorm _
    _ ≤ eps * ‖M.symm x‖ := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact mul_le_mul_of_nonneg_right hres (norm_nonneg _)

theorem twoTargetImage_projection {n : ℕ}
    (U : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (cols : Fin 2 → EuclideanSpace ℂ (Fin n)) (v : DetectorSpace) :
    twoTargetImage (fun j => U.toContinuousLinearMap.adjoint (cols j)) v =
      U.toContinuousLinearMap.adjoint (twoTargetImage cols v) := by
  simp [twoTargetImage]

theorem projected_detector_implies_inverse_target {n : ℕ}
    (M : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (U : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (eps : ℝ) (heps : 0 < eps)
    (hres : ‖M.toContinuousLinearMap.adjoint.comp U.toContinuousLinearMap‖ ≤ eps)
    (cols : Fin 2 → EuclideanSpace ℂ (Fin n))
    (hdet : ∀ v : DetectorSpace, Real.sqrt 2 * ‖v‖ ≤
      ‖twoTargetImage (fun j => U.toContinuousLinearMap.adjoint (cols j)) v‖)
    (v : DetectorSpace) :
    (Real.sqrt 2 / eps) * ‖v‖ ≤ ‖M.symm (twoTargetImage cols v)‖ := by
  have hbound : ‖twoTargetImage (fun j => U.toContinuousLinearMap.adjoint (cols j)) v‖ ≤
      eps * ‖M.symm (twoTargetImage cols v)‖ := by
    rw [twoTargetImage_projection]
    exact adjoint_projection_inverse_bound M U eps hres (twoTargetImage cols v)
  have h := (hdet v).trans hbound
  rw [div_mul_eq_mul_div]
  exact (div_le_iff₀ heps).mpr (by simpa only [mul_comm] using h)

theorem inverse_target_event_measurable {n : ℕ}
    (M : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n)) (a : ℝ) :
    MeasurableSet {cols : Fin 2 → EuclideanSpace ℂ (Fin n) |
      ∀ v : DetectorSpace, a * ‖v‖ ≤ ‖M.symm (twoTargetImage cols v)‖} := by
  have heq : {cols : Fin 2 → EuclideanSpace ℂ (Fin n) |
      ∀ v : DetectorSpace, a * ‖v‖ ≤ ‖M.symm (twoTargetImage cols v)‖} =
      ⋂ v : DetectorSpace, {cols : Fin 2 → EuclideanSpace ℂ (Fin n) |
        a * ‖v‖ ≤ ‖M.symm (twoTargetImage cols v)‖} := by
    ext cols
    simp
  rw [heq]
  exact (isClosed_iInter (fun v =>
    isClosed_le continuous_const (by unfold twoTargetImage; fun_prop))).measurableSet

theorem properGaussian_inverse_target_detection {n : ℕ}
    (M : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (U : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (eps : ℝ) (heps : 0 < eps)
    (hres : ‖M.toContinuousLinearMap.adjoint.comp U.toContinuousLinearMap‖ ≤ eps) :
    ENNReal.ofReal (1 / 384 : ℝ) ≤
      (Measure.pi (fun _ : Fin 2 => properVectorGaussian n))
        {cols | ∀ v : DetectorSpace, (Real.sqrt 2 / eps) * ‖v‖ ≤
          ‖M.symm (twoTargetImage cols v)‖} := by
  let D : Set (Fin 2 → DetectorSpace) :=
    {cols | ∀ v : DetectorSpace, Real.sqrt 2 * ‖v‖ ≤ ‖twoTargetImage cols v‖}
  have hD : MeasurableSet D := by
    have heq : D = ⋂ v : DetectorSpace, {cols : Fin 2 → DetectorSpace |
        Real.sqrt 2 * ‖v‖ ≤ ‖twoTargetImage cols v‖} := by
      ext cols
      simp [D]
    rw [heq]
    exact (isClosed_iInter (fun v =>
      isClosed_le continuous_const (by unfold twoTargetImage; fun_prop))).measurableSet
  have hmap := properGaussian_target_projection_law U
  have hproj : Measurable (fun cols : Fin 2 → EuclideanSpace ℂ (Fin n) =>
      fun j : Fin 2 => U.toContinuousLinearMap.adjoint (cols j)) := by fun_prop
  have hsub : (fun cols : Fin 2 → EuclideanSpace ℂ (Fin n) =>
      fun j : Fin 2 => U.toContinuousLinearMap.adjoint (cols j)) ⁻¹' D ⊆
      {cols | ∀ v : DetectorSpace, (Real.sqrt 2 / eps) * ‖v‖ ≤
        ‖M.symm (twoTargetImage cols v)‖} := by
    intro cols hcols v
    exact projected_detector_implies_inverse_target M U eps heps hres cols hcols v
  calc
    _ ≤ (Measure.pi (fun _ : Fin 2 => properVectorGaussian 2)) D :=
      properGaussian_two_column_detector
    _ = ((Measure.pi (fun _ : Fin 2 => properVectorGaussian n)).map
        (fun cols j => U.toContinuousLinearMap.adjoint (cols j))) D := by rw [hmap]
    _ = _ := Measure.map_apply hproj hD
    _ ≤ _ := measure_mono hsub

#print axioms properGaussian_target_projection_law
#print axioms adjoint_projection_inverse_bound
#print axioms twoTargetImage_projection
#print axioms projected_detector_implies_inverse_target
#print axioms inverse_target_event_measurable
#print axioms properGaussian_inverse_target_detection
end SchurFormal.Gaussian
