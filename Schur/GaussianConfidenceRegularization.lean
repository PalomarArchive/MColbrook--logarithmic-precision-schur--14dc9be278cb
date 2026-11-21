module
public import Schur.GaussianRegularization
public import Schur.DetectorBudget

/-! The unchanged dyadic conditioning and gap choices satisfy the actual
Gaussian regularisation tail, with the alternative C16 internal ledger. -/

public section
namespace SchurFormal.Gaussian
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

theorem gaussianConfidence_failureBudget (n : ℕ) (hn : 0 < n)
    (gamma beta : ℝ) (hg : 0 < gamma) (hb : 0 < beta) :
    9 * (n : ℝ) ^ 3 / (gamma ^ 2 * confidenceCondition n gamma beta ^ 2) +
      2304 * (n : ℝ) ^ 8 * confidenceCondition n gamma beta ^ 8 *
        confidenceGap n gamma beta ^ 6 / gamma ^ 8 ≤ 5 * beta := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht : 0 < confidenceCondition n gamma beta := dyadicRootUp_pos _ _
  have hc := conditionBudget_le (n : ℝ) gamma beta
    (confidenceCondition n gamma beta) hg hb ht
    (confidenceCondition_sufficient n hn gamma beta hg hb)
  have hgap := detector_gapBudget_le (n : ℝ) gamma beta
    (confidenceCondition n gamma beta) (confidenceGap n gamma beta) hnR hg ht
    (confidenceGap_sufficient n hn gamma beta hg hb)
  have heq : 2304 * (n : ℝ) ^ 8 * confidenceCondition n gamma beta ^ 8 *
        confidenceGap n gamma beta ^ 6 / gamma ^ 8 =
      2304 * confidenceCondition n gamma beta ^ 8 *
        confidenceGap n gamma beta ^ 6 * (n : ℝ) ^ 8 / gamma ^ 8 := by ring
  rw [heq]
  linarith

theorem properGaussian_concrete_regularization_tail (n : ℕ) (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (gamma beta : ℝ)
    (hg : 0 < gamma) (hg1 : gamma ≤ 1) (hb : 0 < beta) (hb1 : beta ≤ 1) :
    (Measure.pi (fun _ : Fin n => properVectorGaussian n))
      {rows | spectralNorm (matrixFromRows A (gamma / Real.sqrt (n : ℝ)) rows) ≤ 2 ∧
        ¬ HasSeparatedConditionedSimpleBasis
          (matrixFromRows A (gamma / Real.sqrt (n : ℝ)) rows)
          (confidenceCondition n gamma beta) (confidenceGap n gamma beta)} ≤
      ENNReal.ofReal (5 * beta) := by
  obtain ⟨hr, hr1⟩ := confidenceGap_domain n hn gamma beta hg hg1 hb hb1
  have ht : 0 < confidenceCondition n gamma beta := dyadicRootUp_pos _ _
  exact (normalized_properGaussian_regularization_tail hn A gamma
    (confidenceCondition n gamma beta) (confidenceGap n gamma beta) hg ht hr hr1).trans
      (ENNReal.ofReal_mono (gaussianConfidence_failureBudget n hn gamma beta hg hb))

#print axioms gaussianConfidence_failureBudget
#print axioms properGaussian_concrete_regularization_tail
end SchurFormal.Gaussian
