module
public import Schur.GaussianInverseMajorant
public import Schur.GaussianInverseTransport
public section
namespace SchurFormal.Gaussian
open MeasureTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

theorem inverseTargetMass_lower_of_left_frame {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M)
    (U : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (eps : ℝ) (heps : 0 < eps)
    (hres : ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M).adjoint.comp
      U.toContinuousLinearMap‖ ≤ eps) :
    ENNReal.ofReal (1/384 : ℝ) ≤ inverseTargetMass M eps := by
  obtain ⟨V,hV⟩ := hM
  let E := matrixUnitEuclideanEquiv V
  have hE : E.toContinuousLinearMap =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M := by
    dsimp only [E]
    rw [matrixUnitEuclideanEquiv_toCLM,hV]
  have hresE : ‖E.toContinuousLinearMap.adjoint.comp U.toContinuousLinearMap‖ ≤ eps := by
    rw [hE]
    exact hres
  have hdetect := properGaussian_inverse_target_detection E U eps heps hresE
  have hsub : {cols : Fin 2 → EuclideanSpace ℂ (Fin n) |
      ∀ v : DetectorSpace, (Real.sqrt 2/eps)*‖v‖ ≤ ‖E.symm (twoTargetImage cols v)‖} ⊆
        inverseTargetEvent M eps := by
    intro cols hc
    apply inverseTargetEvent_of_witness M eps cols E hE
    intro v
    have hh : Real.sqrt 2*‖v‖ ≤ ‖E.symm (twoTargetImage cols v)‖*eps :=
      (div_le_iff₀ heps).mp (by simpa only [div_mul_eq_mul_div] using hc v)
    simpa only [mul_comm] using hh
  change ENNReal.ofReal (1/384 : ℝ) ≤
    (Measure.pi (fun _ : Fin 2 => properVectorGaussian n)) (inverseTargetEvent M eps)
  exact hdetect.trans (measure_mono hsub)

#print axioms inverseTargetMass_lower_of_left_frame
end SchurFormal.Gaussian
