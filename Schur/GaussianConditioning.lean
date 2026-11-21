module

public import Schur.GaussianConditioningGeometry
public import Schur.GaussianEntryArrays

/-! The sharp conditioning probability for the actual Gaussian perturbation.
Simple spectrum is proved independently and carries zero failure probability. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Matrix

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

theorem matrixAreaMajorant_tail {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (gamma t : ℝ) (hgamma : 0 < gamma) (ht : 0 < t) :
    (Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n))))
      {rows | ENNReal.ofReal (t ^ 2 / (n : ℝ)) ≤ matrixAreaMajorant
        (matrixFromRows A (gamma / Real.sqrt (2 * (n : ℝ))) rows)} ≤
      ENNReal.ofReal (9 * (n : ℝ) ^ 3 / (gamma ^ 2 * t ^ 2)) := by
  let sigma := gamma / Real.sqrt (2 * (n : ℝ))
  let mu := Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n)))
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcpos : 0 < t ^ 2 / (n : ℝ) := by positivity
  have hc0 : ENNReal.ofReal (t ^ 2 / (n : ℝ)) ≠ 0 :=
    ne_of_gt (ENNReal.ofReal_pos.mpr hcpos)
  change mu {rows | ENNReal.ofReal (t ^ 2 / (n : ℝ)) ≤
    matrixAreaMajorant (matrixFromRows A sigma rows)} ≤ _
  calc
    _ ≤ (∫⁻ rows, matrixAreaMajorant (matrixFromRows A sigma rows) ∂mu) /
        ENNReal.ofReal (t ^ 2 / (n : ℝ)) :=
      meas_ge_le_lintegral_div (measurable_matrixAreaMajorant A sigma).aemeasurable
        hc0 ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (9 * (n : ℝ) ^ 2 / gamma ^ 2) /
        ENNReal.ofReal (t ^ 2 / (n : ℝ)) := by
      gcongr
      exact expected_matrixAreaMajorant hn A gamma hgamma
    _ = ENNReal.ofReal (9 * (n : ℝ) ^ 3 / (gamma ^ 2 * t ^ 2)) := by
      rw [← ENNReal.ofReal_div_of_pos hcpos]
      congr 1
      field_simp [hnR.ne', ht.ne', hgamma.ne']

theorem gaussianRows_conditioning_tail {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (gamma t : ℝ) (hgamma : 0 < gamma) (ht : 0 < t) :
    (Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n))))
      {rows | spectralNorm (matrixFromRows A (gamma / Real.sqrt (2 * (n : ℝ))) rows) ≤ 2 ∧
        ¬ HasConditionedSimpleBasis
          (matrixFromRows A (gamma / Real.sqrt (2 * (n : ℝ))) rows) t} ≤
      ENNReal.ofReal (9 * (n : ℝ) ^ 3 / (gamma ^ 2 * t ^ 2)) := by
  let sigma := gamma / Real.sqrt (2 * (n : ℝ))
  let mu := Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n)))
  let bad : Set (Fin n → EuclideanSpace ℂ (Fin n)) :=
    {rows | spectralNorm (matrixFromRows A sigma rows) ≤ 2 ∧
      ¬ HasConditionedSimpleBasis (matrixFromRows A sigma rows) t}
  let nonsimple : Set (Fin n → EuclideanSpace ℂ (Fin n)) :=
    {rows | ¬ (matrixFromRows A sigma rows).charpoly.Separable}
  let tail : Set (Fin n → EuclideanSpace ℂ (Fin n)) :=
    {rows | ENNReal.ofReal (t ^ 2 / (n : ℝ)) ≤
      matrixAreaMajorant (matrixFromRows A sigma rows)}
  have hsigma : sigma ≠ 0 := by
    dsimp [sigma]
    apply ne_of_gt
    exact div_pos hgamma (Real.sqrt_pos.mpr (by exact_mod_cast Nat.mul_pos (by omega) hn))
  have hnull : mu nonsimple = 0 := gaussianRows_charpoly_separable_ae A sigma hsigma
  have hsub : bad ⊆ nonsimple ∪ tail := by
    intro rows hbad
    by_cases hsep : (matrixFromRows A sigma rows).charpoly.Separable
    · apply Or.inr
      by_contra hnot
      have harea : matrixAreaMajorant (matrixFromRows A sigma rows) ≤
          ENNReal.ofReal (t ^ 2 / (n : ℝ)) := (lt_of_not_ge hnot).le
      exact hbad.2 (conditionedSimpleBasis_of_areaMajorant hn _ hsep hbad.1 t ht harea)
    · exact Or.inl hsep
  change mu bad ≤ _
  calc
    _ ≤ mu (nonsimple ∪ tail) := measure_mono hsub
    _ ≤ mu nonsimple + mu tail := measure_union_le _ _
    _ = mu tail := by rw [hnull, zero_add]
    _ ≤ _ := matrixAreaMajorant_tail hn A gamma t hgamma ht

#print axioms matrixAreaMajorant_tail
#print axioms gaussianRows_conditioning_tail

end SchurFormal.Gaussian
