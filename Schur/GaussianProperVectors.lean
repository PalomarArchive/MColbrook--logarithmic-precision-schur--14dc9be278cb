module

public import Schur.GaussianScaling

public section
namespace SchurFormal.Gaussian
open MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def properVectorGaussian (n : ℕ) :
    Measure (EuclideanSpace ℂ (Fin n)) :=
  (Measure.pi (fun _ : Fin n => complexGaussian 0 1)).map (WithLp.toLp 2)

instance properVectorGaussian_probability (n : ℕ) :
    IsProbabilityMeasure (properVectorGaussian n) := by
  unfold properVectorGaussian
  infer_instance

theorem properVectorGaussian_scaled (n : ℕ) :
    properVectorGaussian n =
      (stdGaussian (EuclideanSpace ℂ (Fin n))).map
        (fun x => ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • x)) :=
  complexGaussian_one_pi

theorem properVectorGaussian_map_adjoint_isometry {n m : ℕ}
    (U : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    (properVectorGaussian n).map U.toContinuousLinearMap.adjoint =
      properVectorGaussian m := by
  rw [properVectorGaussian_scaled, properVectorGaussian_scaled]
  have hs (k : ℕ) : Measurable (fun x : EuclideanSpace ℂ (Fin k) =>
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • x)) := by fun_prop
  have hU := U.toContinuousLinearMap.adjoint.continuous.measurable
  calc
    _ = ((stdGaussian (EuclideanSpace ℂ (Fin n))).map
        U.toContinuousLinearMap.adjoint).map
          (fun x => ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • x)) := by
      rw [Measure.map_map hU (hs n), Measure.map_map (hs m) hU]
      congr 1
      funext x
      exact map_smul _ _ _
    _ = _ := by rw [stdGaussian_map_adjoint_isometry U]

theorem properVectorGaussian_map_unitary {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    (properVectorGaussian n).map U = properVectorGaussian n := by
  let Ur : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℂ (Fin n) :=
    { toLinearEquiv := U.toLinearEquiv.restrictScalars ℝ
      norm_map' := U.norm_map }
  have hstd : (stdGaussian (EuclideanSpace ℂ (Fin n))).map U =
      stdGaussian (EuclideanSpace ℂ (Fin n)) := stdGaussian_map Ur
  have hs : Measurable (fun x : EuclideanSpace ℂ (Fin n) =>
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • x)) := by fun_prop
  calc
    _ = ((stdGaussian (EuclideanSpace ℂ (Fin n))).map
        (fun x => ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • x))).map U := by
      rw [properVectorGaussian_scaled]
    _ = ((stdGaussian (EuclideanSpace ℂ (Fin n))).map U).map
        (fun x => ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • x)) := by
      rw [Measure.map_map U.continuous.measurable hs,
        Measure.map_map hs U.continuous.measurable]
      congr 1
      funext x
      exact map_smul _ _ _
    _ = properVectorGaussian n := by
      rw [hstd]
      exact (properVectorGaussian_scaled n).symm

end SchurFormal.Gaussian
