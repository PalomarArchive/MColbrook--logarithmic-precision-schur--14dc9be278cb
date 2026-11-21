module

public import Schur.GaussianFatou

/-! A measurable area majorant with the sharp expected dimension factor. -/

public section

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal Matrix

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def areaSequence (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)

theorem areaSequence_pos (k : ℕ) : 0 < areaSequence k := by
  unfold areaSequence
  positivity

theorem areaSequence_tendsto : Tendsto areaSequence atTop (nhds 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

@[expose] noncomputable def columnAreaMajorant {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) : ℝ≥0∞ :=
  liminf (fun k => ENNReal.ofReal ((Real.pi * (areaSequence k) ^ 2)⁻¹) *
    volume ({z : ℂ | 1 / areaSequence k <
      ‖inverseColumn (z • (1 : Matrix (Fin n) (Fin n) ℂ) - M) j‖} ∩ Metric.ball 0 3)) atTop

@[expose] noncomputable def matrixAreaMajorant {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) : ℝ≥0∞ := ∑ j, columnAreaMajorant M j

theorem measurable_columnAreaMajorant {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma : ℝ) (j : Fin n) :
    Measurable (fun rows => columnAreaMajorant (matrixFromRows A sigma rows) j) := by
  change Measurable (fun rows => liminf (fun k =>
    ENNReal.ofReal ((Real.pi * (areaSequence k) ^ 2)⁻¹) *
      volume (resolventColumnRegion A sigma j (areaSequence k) rows)) atTop)
  exact Measurable.liminf (fun k =>
    (measurable_resolventColumn_area A sigma j (areaSequence k)).const_mul _)

theorem measurable_matrixAreaMajorant {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma : ℝ) :
    Measurable (fun rows => matrixAreaMajorant (matrixFromRows A sigma rows)) := by
  have hm (j : Fin n) := measurable_columnAreaMajorant A sigma j
  unfold matrixAreaMajorant
  fun_prop

theorem expected_matrixAreaMajorant {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (gamma : ℝ) (hgamma : 0 < gamma) :
    (∫⁻ rows, matrixAreaMajorant
      (matrixFromRows A (gamma / Real.sqrt (2 * (n : ℝ))) rows)
      ∂(Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n))))) ≤
        ENNReal.ofReal (9 * (n : ℝ) ^ 2 / gamma ^ 2) := by
  let sigma := gamma / Real.sqrt (2 * (n : ℝ))
  change (∫⁻ rows, ∑ j, columnAreaMajorant (matrixFromRows A sigma rows) j
    ∂(Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n))))) ≤ _
  rw [lintegral_finsetSum _ (fun j _ => measurable_columnAreaMajorant A sigma j)]
  calc
    _ ≤ ∑ _j : Fin n, ENNReal.ofReal (9 * (n : ℝ) / gamma ^ 2) := by
      apply Finset.sum_le_sum
      intro j _
      exact expected_resolventColumn_area_liminf hn A j gamma hgamma areaSequence areaSequence_pos
    _ = ENNReal.ofReal (9 * (n : ℝ) ^ 2 / gamma ^ 2) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1
      ring

#print axioms areaSequence_pos
#print axioms areaSequence_tendsto
#print axioms measurable_columnAreaMajorant
#print axioms measurable_matrixAreaMajorant
#print axioms expected_matrixAreaMajorant

end SchurFormal.Gaussian
