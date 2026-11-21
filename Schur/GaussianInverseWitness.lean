module
public import Schur.GaussianUnitMatrix
public section
namespace SchurFormal.Gaussian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem matrixInverseOperator_of_equiv {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ)
    (E : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (hE : E.toContinuousLinearMap = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M⁻¹ = E.symm.toContinuousLinearMap := by
  let N := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm E.symm.toContinuousLinearMap
  have hN : N*M = 1 := by
    apply (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).injective
    rw [map_mul,map_one]
    change ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))
      ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm E.symm.toContinuousLinearMap)) *
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M = 1
    rw [StarAlgEquiv.apply_symm_apply,← hE]
    apply ContinuousLinearMap.ext
    intro x
    exact E.symm_apply_apply x
  have hi : M⁻¹ = N := Matrix.inv_eq_left_inv hN
  rw [hi]
  exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).apply_symm_apply _

end SchurFormal.Gaussian
