module

public import Schur.GaussianNonsingular
public import Schur.GaussianProperConditioning

/-! Fixed-shift nonsingularity under the same proper Gaussian row convention
used by the inverse-target bound. The scaling equivalence also covers outer sets. -/

public section
namespace SchurFormal.Gaussian
open MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem properGaussianRows_det_zero_null {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma : ℝ) (hsigma : sigma ≠ 0) :
    (Measure.pi (fun _ : Fin n => properVectorGaussian n))
      {rows | (matrixFromRows A sigma rows).det = 0} = 0 := by
  rw [← properRows_scaled_stdGaussian n, MeasurableEquiv.map_apply]
  have heq :
      (rowScaleEquiv n (Real.sqrt 2)⁻¹ (by positivity)) ⁻¹'
        {rows | (matrixFromRows A sigma rows).det = 0} =
      {rows | (matrixFromRows A (sigma * (Real.sqrt 2)⁻¹) rows).det = 0} := by
    ext rows
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, matrixFromRows_scaled]
  rw [heq]
  exact gaussianRows_det_zero_null A (sigma * (Real.sqrt 2)⁻¹)
    (mul_ne_zero hsigma (by positivity))

theorem properGaussianRows_shift_unit_ae {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma : ℝ) (hsigma : sigma ≠ 0) (z : ℂ) :
    ∀ᵐ rows ∂(Measure.pi (fun _ : Fin n => properVectorGaussian n)),
      IsUnit (matrixFromRows A sigma rows - z • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  have hz := properGaussianRows_det_zero_null (A - z • 1) sigma hsigma
  have hm (rows : Fin n → EuclideanSpace ℂ (Fin n)) :
      matrixFromRows (A - z • 1) sigma rows =
        matrixFromRows A sigma rows - z • 1 := by
    ext i j
    simp [matrixFromRows]
    ring
  simp_rw [hm] at hz
  rw [ae_iff]
  have heq : {rows | ¬ IsUnit (matrixFromRows A sigma rows - z •
      (1 : Matrix (Fin n) (Fin n) ℂ))} =
      {rows | (matrixFromRows A sigma rows - z •
        (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0} := by
    ext rows
    simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [heq]
  exact hz

#print axioms properGaussianRows_det_zero_null
#print axioms properGaussianRows_shift_unit_ae
end SchurFormal.Gaussian
