module

public import Schur.GaussianRows
public import Schur.GaussianIsotropy

/-! Uniform vector-resolvent tails for the actual Gaussian matrix law.
The inverse is the total nonsingular matrix inverse, including its zero singular branch. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

theorem stdGaussian_neg {n : ℕ} :
    (stdGaussian (EuclideanSpace ℂ (Fin n))).map (fun x => -x) =
      stdGaussian (EuclideanSpace ℂ (Fin n)) := by
  have h := stdGaussian_map_complex_of_adjoint_norm
    (-(ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)))) (fun _ => by simp)
  change (stdGaussian (EuclideanSpace ℂ (Fin n))).map (fun x => -x) =
    stdGaussian (EuclideanSpace ℂ (Fin n)) at h
  exact h

theorem gaussianRows_map_neg {n : ℕ} :
    (Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n)))).map
      (fun rows i => -(rows i)) =
      Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n))) := by
  have h := Measure.pi_map_pi
    (μ := fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n)))
    (f := fun _ : Fin n => fun x => -x) (fun _ => measurable_neg.aemeasurable)
  simpa only [stdGaussian_neg] using h

theorem matrixFromRows_resolvent_identity {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma : ℝ) (z : ℂ)
    (rows : Fin n → EuclideanSpace ℂ (Fin n)) :
    matrixFromRows (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A) sigma (fun i => -(rows i)) =
      z • (1 : Matrix (Fin n) (Fin n) ℂ) - matrixFromRows A sigma rows := by
  ext i k
  simp [matrixFromRows, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem normalizedGaussianRows_resolventColumn_tail {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) (z : ℂ) (gamma eps : ℝ)
    (hgamma : 0 < gamma) (heps : 0 < eps) :
    (Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n))))
      {rows | 1 / eps < ‖inverseColumn
        (z • (1 : Matrix (Fin n) (Fin n) ℂ) -
          matrixFromRows A (gamma / Real.sqrt (2 * (n : ℝ))) rows) j‖} ≤
      ENNReal.ofReal ((n : ℝ) * eps ^ 2 / gamma ^ 2) := by
  let sigma := gamma / Real.sqrt (2 * (n : ℝ))
  let S : Set (Fin n → EuclideanSpace ℂ (Fin n)) :=
    {rows | 1 / eps < ‖inverseColumn
      (matrixFromRows (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A) sigma rows) j‖}
  have hS : MeasurableSet S := measurableSet_Ioi.preimage
    (((measurable_inverseColumn j).comp
      (measurable_matrixFromRows (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A) sigma)).norm)
  have heq : {rows | 1 / eps < ‖inverseColumn
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) - matrixFromRows A sigma rows) j‖} =
      (fun rows : Fin n → EuclideanSpace ℂ (Fin n) => fun i => -(rows i)) ⁻¹' S := by
    ext rows
    change (1 / eps < ‖inverseColumn
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) - matrixFromRows A sigma rows) j‖) ↔
      (1 / eps < ‖inverseColumn
        (matrixFromRows (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A) sigma (fun i => -(rows i))) j‖)
    rw [matrixFromRows_resolvent_identity]
  change (Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n))))
    {rows | 1 / eps < ‖inverseColumn
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) - matrixFromRows A sigma rows) j‖} ≤ _
  rw [heq, ← Measure.map_apply (by fun_prop) hS, gaussianRows_map_neg]
  exact normalizedGaussianRows_inverseColumn_tail hn
    (z • (1 : Matrix (Fin n) (Fin n) ℂ) - A) j gamma eps hgamma heps

theorem measurable_resolventColumn {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma : ℝ) (j : Fin n) :
    Measurable (fun p : (Fin n → EuclideanSpace ℂ (Fin n)) × ℂ =>
      inverseColumn (p.2 • (1 : Matrix (Fin n) (Fin n) ℂ) - matrixFromRows A sigma p.1) j) := by
  have hM : Measurable (fun p : (Fin n → EuclideanSpace ℂ (Fin n)) × ℂ =>
      p.2 • (1 : Matrix (Fin n) (Fin n) ℂ) - matrixFromRows A sigma p.1) := by
    apply Measurable.of_eval_matrix
    intro i k
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, matrixFromRows]
    fun_prop
  exact (measurable_inverseColumn j).comp hM

#print axioms stdGaussian_neg
#print axioms gaussianRows_map_neg
#print axioms matrixFromRows_resolvent_identity
#print axioms normalizedGaussianRows_resolventColumn_tail
#print axioms measurable_resolventColumn

end SchurFormal.Gaussian
