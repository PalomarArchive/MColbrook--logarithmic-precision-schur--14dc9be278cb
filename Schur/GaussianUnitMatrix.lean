module

public import Schur.GaussianInvariantFrame

/-! An actual unit matrix acts as a Euclidean continuous linear equivalence.
The inverse is the specified nonsingular matrix inverse. -/

public section
namespace SchurFormal.Gaussian
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def matrixUnitEuclideanEquiv {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n) :=
  let w := Units.map (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).toMonoidHom V
  { toLinearEquiv :=
      { toLinearMap := (w : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)).toLinearMap
        invFun := fun x => w.inv x
        left_inv := fun x => congrArg
          (fun F : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) => F x)
            (Units.inv_mul w)
        right_inv := fun x => congrArg
          (fun F : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) => F x)
            (Units.mul_inv w) }
    continuous_toFun := (w : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)).continuous
    continuous_invFun :=
      w.inv.continuous }

theorem matrixUnitEuclideanEquiv_toCLM {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (matrixUnitEuclideanEquiv V).toContinuousLinearMap =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (V : Matrix (Fin n) (Fin n) ℂ) := rfl

theorem matrixUnitEuclideanEquiv_symm_toCLM_units {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (matrixUnitEuclideanEquiv V).symm.toContinuousLinearMap =
      (matrixUnitEuclideanEquiv V⁻¹).toContinuousLinearMap := rfl

theorem matrixUnitEuclideanEquiv_symm_toCLM {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (matrixUnitEuclideanEquiv V).symm.toContinuousLinearMap =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (V : Matrix (Fin n) (Fin n) ℂ)⁻¹ := by
  rw [matrixUnitEuclideanEquiv_symm_toCLM_units, matrixUnitEuclideanEquiv_toCLM,
    Matrix.coe_units_inv]

theorem matrixUnitEuclideanEquiv_norm {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    ‖(matrixUnitEuclideanEquiv V).toContinuousLinearMap‖ =
      spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) := by
  rw [matrixUnitEuclideanEquiv_toCLM]
  exact (spectralNorm_eq_opNorm _).symm

theorem matrixUnitEuclideanEquiv_symm_norm {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    ‖(matrixUnitEuclideanEquiv V).symm.toContinuousLinearMap‖ =
      spectralNorm (V : Matrix (Fin n) (Fin n) ℂ)⁻¹ := by
  rw [matrixUnitEuclideanEquiv_symm_toCLM]
  exact (spectralNorm_eq_opNorm _).symm

theorem matrixUnitEuclideanEquiv_star_toCLM {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    (matrixUnitEuclideanEquiv (star V)).toContinuousLinearMap =
      (matrixUnitEuclideanEquiv V).toContinuousLinearMap.adjoint := by
  rw [matrixUnitEuclideanEquiv_toCLM, matrixUnitEuclideanEquiv_toCLM]
  change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
    (star (V : Matrix (Fin n) (Fin n) ℂ)) =
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (V : Matrix (Fin n) (Fin n) ℂ)).adjoint
  rw [map_star, ContinuousLinearMap.star_eq_adjoint]

#print axioms matrixUnitEuclideanEquiv_toCLM
#print axioms matrixUnitEuclideanEquiv_symm_toCLM_units
#print axioms matrixUnitEuclideanEquiv_symm_toCLM
#print axioms matrixUnitEuclideanEquiv_norm
#print axioms matrixUnitEuclideanEquiv_symm_norm
#print axioms matrixUnitEuclideanEquiv_star_toCLM
end SchurFormal.Gaussian
