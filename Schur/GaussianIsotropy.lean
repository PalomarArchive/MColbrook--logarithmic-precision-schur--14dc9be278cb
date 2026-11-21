module

public import Schur.GaussianScalar

/-! Actual complex-linear images of the standard real Gaussian law.
The Euclidean real/complex inner-product bridge fixes both conventions explicitly. -/

public section

open MeasureTheory ProbabilityTheory

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

theorem stdGaussian_map_complex_of_adjoint_norm {n m : ℕ}
    (L : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m))
    (hL : ∀ t, ‖L.adjoint t‖ = ‖t‖) :
    (stdGaussian (EuclideanSpace ℂ (Fin n))).map L =
      stdGaussian (EuclideanSpace ℂ (Fin m)) := by
  let Lr := L.restrictScalars ℝ
  have hadj (t : EuclideanSpace ℂ (Fin m)) : Lr.adjoint t = L.adjoint t := by
    apply ext_inner_right ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_left]
    change inner ℝ t (L x) = inner ℝ (L.adjoint t) x
    rw [euclidean_real_inner_eq_re_inner, euclidean_real_inner_eq_re_inner,
      ContinuousLinearMap.adjoint_inner_left]
  change (stdGaussian (EuclideanSpace ℂ (Fin n))).map Lr = _
  apply stdGaussian_map_of_adjoint_norm Lr
  intro t
  rw [hadj, hL]

/-- Orthogonal complex coordinates of an isotropic Gaussian have their actual
joint standard law, with no independence hypothesis added. -/
theorem stdGaussian_map_adjoint_isometry {n m : ℕ}
    (U : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    (stdGaussian (EuclideanSpace ℂ (Fin n))).map U.toContinuousLinearMap.adjoint =
      stdGaussian (EuclideanSpace ℂ (Fin m)) := by
  apply stdGaussian_map_complex_of_adjoint_norm U.toContinuousLinearMap.adjoint
  intro t
  rw [ContinuousLinearMap.adjoint_adjoint]
  exact U.norm_map t

#print axioms stdGaussian_map_complex_of_adjoint_norm
#print axioms stdGaussian_map_adjoint_isometry

end SchurFormal.Gaussian
