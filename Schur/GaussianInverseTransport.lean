module
public import Schur.GaussianInverseEvent
public import Schur.GaussianInverseWitness
public section
namespace SchurFormal.Gaussian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem inverseTargetEvent_of_witness {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (eps : ℝ)
    (cols : Fin 2 → EuclideanSpace ℂ (Fin n))
    (E : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (hE : E.toContinuousLinearMap = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M)
    (hcols : ∀ v : DetectorSpace,
      Real.sqrt 2 * ‖v‖ ≤ eps * ‖E.symm (twoTargetImage cols v)‖) :
    cols ∈ inverseTargetEvent M eps := by
  intro v
  change Real.sqrt 2 * ‖v‖ ≤ eps *
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M⁻¹ (twoTargetImage cols v)‖
  rw [matrixInverseOperator_of_equiv M E hE]
  exact hcols v

theorem inverseTargetEvent_iff_witness {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (eps : ℝ)
    (cols : Fin 2 → EuclideanSpace ℂ (Fin n)) :
    cols ∈ inverseTargetEvent M eps ↔
      ∃ E : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n),
        E.toContinuousLinearMap = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M ∧
        ∀ v : DetectorSpace, Real.sqrt 2 * ‖v‖ ≤ eps * ‖E.symm (twoTargetImage cols v)‖ := by
  constructor
  · exact inverseTargetEvent_witness M eps cols
  · rintro ⟨E,hE,hcols⟩
    exact inverseTargetEvent_of_witness M eps cols E hE hcols

end SchurFormal.Gaussian
