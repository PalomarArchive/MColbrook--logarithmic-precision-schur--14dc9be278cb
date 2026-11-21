module
public import Schur.GaussianGap
public import Schur.GaussianProperConditioning

/-! Joint simple spectrum, conditioning and separation for the actual
normalised proper Gaussian perturbation, before finite-sampler transfer. -/

public section
namespace SchurFormal.Gaussian
open MeasureTheory SchurFormal.MatrixNewton
open scoped ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def HasSeparatedConditionedSimpleBasis {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (t r : ℝ) : Prop :=
  ∃ (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ),
    Function.Injective lam ∧ M = similarDiagonal V lam ∧
    spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ t ∧
    ∀ i j, i ≠ j → r ≤ ‖lam i - lam j‖

theorem failed_separated_basis_subset {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (t r : ℝ)
    (hbad : ¬ HasSeparatedConditionedSimpleBasis M t r) :
    ¬ HasConditionedSimpleBasis M t ∨ HasConditionedClosePair M t r := by
  classical
  by_cases hc : HasConditionedSimpleBasis M t
  · right
    obtain ⟨V, lam, hinj, hM, hcond⟩ := hc
    have hex : ∃ i j : Fin n, i ≠ j ∧ ‖lam i - lam j‖ < r := by
      by_contra hnot
      apply hbad
      refine ⟨V, lam, hinj, hM, hcond, ?_⟩
      intro i j hij
      exact le_of_not_gt (fun hlt => hnot ⟨i, j, hij, hlt⟩)
    obtain ⟨i, j, hij, hclose⟩ := hex
    exact ⟨V, lam, i, j, hij, hM, hcond, hclose.le⟩
  · exact Or.inl hc

theorem normalized_properGaussian_regularization_tail {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (gamma t r : ℝ)
    (hgamma : 0 < gamma) (ht : 0 < t) (hr : 0 < r) (hr1 : r ≤ 1) :
    (Measure.pi (fun _ : Fin n => properVectorGaussian n))
      {rows | spectralNorm (matrixFromRows A (gamma / Real.sqrt (n : ℝ)) rows) ≤ 2 ∧
        ¬ HasSeparatedConditionedSimpleBasis
          (matrixFromRows A (gamma / Real.sqrt (n : ℝ)) rows) t r} ≤
      ENNReal.ofReal (9 * (n : ℝ) ^ 3 / (gamma ^ 2 * t ^ 2) +
        2304 * (n : ℝ) ^ 8 * t ^ 8 * r ^ 6 / gamma ^ 8) := by
  let mu := Measure.pi (fun _ : Fin n => properVectorGaussian n)
  let M := fun rows => matrixFromRows A (gamma / Real.sqrt (n : ℝ)) rows
  let C := {rows | spectralNorm (M rows) ≤ 2 ∧ ¬ HasConditionedSimpleBasis (M rows) t}
  let G := {rows | spectralNorm (M rows) ≤ 2 ∧ HasConditionedClosePair (M rows) t r}
  have hsub : {rows | spectralNorm (M rows) ≤ 2 ∧
      ¬ HasSeparatedConditionedSimpleBasis (M rows) t r} ⊆ C ∪ G := by
    intro rows hrows
    rcases failed_separated_basis_subset (M rows) t r hrows.2 with hc | hg
    · exact Or.inl ⟨hrows.1, hc⟩
    · exact Or.inr ⟨hrows.1, hg⟩
  calc
    _ ≤ mu (C ∪ G) := measure_mono hsub
    _ ≤ mu C + mu G := measure_union_le _ _
    _ ≤ ENNReal.ofReal (9 * (n : ℝ) ^ 3 / (gamma ^ 2 * t ^ 2)) +
        ENNReal.ofReal (2304 * (n : ℝ) ^ 8 * t ^ 8 * r ^ 6 / gamma ^ 8) :=
      add_le_add (properGaussianRows_conditioning_tail hn A gamma t hgamma ht)
        (normalized_properGaussian_conditioned_gap_tail hn A gamma t r hgamma ht hr hr1)
    _ = _ := (ENNReal.ofReal_add (by positivity) (by positivity)).symm

#print axioms failed_separated_basis_subset
#print axioms normalized_properGaussian_regularization_tail
end SchurFormal.Gaussian
