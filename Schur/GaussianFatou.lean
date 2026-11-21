module

public import Schur.GaussianArea

/-! Fatou's lemma for the actual vector-pseudospectral area majorant. -/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

theorem measurable_resolventColumn_area {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma : ℝ) (j : Fin n) (eps : ℝ) :
    Measurable (fun rows => volume (resolventColumnRegion A sigma j eps rows)) := by
  let S : Set ((Fin n → EuclideanSpace ℂ (Fin n)) × ℂ) :=
    {p | 1 / eps < ‖inverseColumn
      (p.2 • (1 : Matrix (Fin n) (Fin n) ℂ) - matrixFromRows A sigma p.1) j‖} ∩
      Prod.snd ⁻¹' Metric.ball 0 3
  have hS : MeasurableSet S :=
    (measurableSet_Ioi.preimage ((measurable_resolventColumn A sigma j).norm)).inter
      (Metric.isOpen_ball.measurableSet.preimage measurable_snd)
  exact measurable_measure_prodMk_left (ν := volume) hS

/-- The expected normalized lower-limit area has the original sharp dimension
factor. No eigenspace or conditioning event is a premise. -/
theorem expected_resolventColumn_area_liminf {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) (gamma : ℝ)
    (hgamma : 0 < gamma) (eps : ℕ → ℝ) (heps : ∀ k, 0 < eps k) :
    (∫⁻ rows, liminf (fun k => ENNReal.ofReal ((Real.pi * (eps k) ^ 2)⁻¹) *
      volume (resolventColumnRegion A (gamma / Real.sqrt (2 * (n : ℝ))) j (eps k) rows)) atTop
      ∂(Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n))))) ≤
      ENNReal.ofReal (9 * (n : ℝ) / gamma ^ 2) := by
  let mu := Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n)))
  let sigma := gamma / Real.sqrt (2 * (n : ℝ))
  let f : ℕ → (Fin n → EuclideanSpace ℂ (Fin n)) → ℝ≥0∞ := fun k rows =>
    ENNReal.ofReal ((Real.pi * (eps k) ^ 2)⁻¹) *
      volume (resolventColumnRegion A sigma j (eps k) rows)
  have hmeas (k : ℕ) : Measurable (f k) :=
    (measurable_resolventColumn_area A sigma j (eps k)).const_mul _
  have hbound (k : ℕ) : (∫⁻ rows, f k rows ∂mu) ≤
      ENNReal.ofReal (9 * (n : ℝ) / gamma ^ 2) := by
    dsimp [f]
    rw [lintegral_const_mul _ (measurable_resolventColumn_area A sigma j (eps k))]
    calc
      _ ≤ ENNReal.ofReal ((Real.pi * (eps k) ^ 2)⁻¹) *
          ENNReal.ofReal (9 * Real.pi * (n : ℝ) * (eps k) ^ 2 / gamma ^ 2) :=
        by
          gcongr
          exact expected_resolventColumn_area hn A j gamma (eps k) hgamma (heps k)
      _ = ENNReal.ofReal (9 * (n : ℝ) / gamma ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp [ne_of_gt Real.pi_pos, ne_of_gt (heps k)]
  change (∫⁻ rows, liminf (fun k => f k rows) atTop ∂mu) ≤ _
  exact (lintegral_liminf_le hmeas).trans
    (Filter.liminf_le_of_frequently_le (Filter.Eventually.frequently
      (Filter.Eventually.of_forall hbound)))

#print axioms measurable_resolventColumn_area
#print axioms expected_resolventColumn_area_liminf

end SchurFormal.Gaussian
