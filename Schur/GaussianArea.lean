module

public import Schur.GaussianResolvent

/-! The expected vector-pseudospectral area bound with the exact dimension factor.
The deterministic pole-area limit and the eigenvector-condition argument remain separate. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def resolventColumnRegion {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma : ℝ) (j : Fin n) (eps : ℝ)
    (rows : Fin n → EuclideanSpace ℂ (Fin n)) : Set ℂ :=
  {z | 1 / eps < ‖inverseColumn
    (z • (1 : Matrix (Fin n) (Fin n) ℂ) - matrixFromRows A sigma rows) j‖} ∩ Metric.ball 0 3

/-- Sharp expected area for one actual Gaussian resolvent column. -/
theorem expected_resolventColumn_area {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) (gamma eps : ℝ)
    (hgamma : 0 < gamma) (heps : 0 < eps) :
    (∫⁻ rows, volume (resolventColumnRegion A (gamma / Real.sqrt (2 * (n : ℝ))) j eps rows)
      ∂(Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n))))) ≤
      ENNReal.ofReal (9 * Real.pi * (n : ℝ) * eps ^ 2 / gamma ^ 2) := by
  let mu := Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n)))
  let nu : Measure ℂ := volume.restrict (Metric.ball 0 3)
  let sigma := gamma / Real.sqrt (2 * (n : ℝ))
  let b : ℝ≥0∞ := ENNReal.ofReal ((n : ℝ) * eps ^ 2 / gamma ^ 2)
  let S : Set ((Fin n → EuclideanSpace ℂ (Fin n)) × ℂ) :=
    {p | 1 / eps < ‖inverseColumn
      (p.2 • (1 : Matrix (Fin n) (Fin n) ℂ) - matrixFromRows A sigma p.1) j‖}
  have hS : MeasurableSet S :=
    measurableSet_Ioi.preimage ((measurable_resolventColumn A sigma j).norm)
  have harea : (∫⁻ rows, volume (resolventColumnRegion A sigma j eps rows) ∂mu) =
      mu.prod nu S := by
    rw [Measure.prod_apply hS]
    apply lintegral_congr
    intro rows
    have hf : MeasurableSet (Prod.mk rows ⁻¹' S) := hS.preimage (by fun_prop)
    change volume (resolventColumnRegion A sigma j eps rows) =
      (volume.restrict (Metric.ball (0 : ℂ) 3)) (Prod.mk rows ⁻¹' S)
    rw [Measure.restrict_apply hf]
    rfl
  have htail (z : ℂ) : mu ((fun rows => (rows, z)) ⁻¹' S) ≤ b := by
    exact normalizedGaussianRows_resolventColumn_tail hn A j z gamma eps hgamma heps
  have hvol : nu Set.univ = ENNReal.ofReal (9 * Real.pi) := by
    dsimp [nu]
    rw [Measure.restrict_apply_univ, Complex.volume_ball, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 3),
      ← ENNReal.ofReal_mul (sq_nonneg (3 : ℝ))]
    norm_num
  change (∫⁻ rows, volume (resolventColumnRegion A sigma j eps rows) ∂mu) ≤ _
  rw [harea, Measure.prod_apply_symm hS]
  calc
    _ ≤ ∫⁻ _z : ℂ, b ∂nu := lintegral_mono htail
    _ = b * nu Set.univ := lintegral_const b
    _ = b * ENNReal.ofReal (9 * Real.pi) := by rw [hvol]
    _ = ENNReal.ofReal (9 * Real.pi * (n : ℝ) * eps ^ 2 / gamma ^ 2) := by
      change ENNReal.ofReal ((n : ℝ) * eps ^ 2 / gamma ^ 2) * ENNReal.ofReal (9 * Real.pi) = _
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

#print axioms expected_resolventColumn_area

end SchurFormal.Gaussian
