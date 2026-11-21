module
public import Schur.FullCapFreshPackets
public import Schur.GaussianFreshRange

/-! The actual capped-tape range failure count, gated by a deterministic
admissible-history event. No success of a previous or future sample is assumed. -/

public section
namespace SchurFormal.Gaussian
open RandomWordVM SchurFormal.AdaptiveHistory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem finite_admissible_range_failure_charge (m r : ℕ)
    (P : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
    (theta : ℝ) (htheta : 0 < theta) (b : ℕ) (hb : 2 ≤ b)
    (ell : ℕ) (hell : 19 ≤ ell) (zeta : ℝ) (hz : 0 < zeta) (hz1 : zeta ≤ 1 / 4)
    (mU : ℕ)
    (hmesh : 1 / ((2 ^ mU : ℕ) : ℝ) ≤ zeta * dyadicValue ell ^ 2 / 64)
    (hprecision : roundingUnit b ≤ zeta * dyadicValue ell /
      ((2 : ℝ) ^ 60 * ((ell : ℝ) + 1) ^ 2 *
        ((samplerSeriesCount ell zeta : ℝ) + 1) ^ 2)) :
    uniformFiniteProbability (fun bits =>
      RangeHistoryAdmissible P r ∧
        ¬ RangeSampleWitness m r b (samplerSeriesCount ell zeta) ell mU P zeta theta bits) ≤
      ((m * r : ℕ) : ℝ) * (6 * dyadicValue ell + theta ^ 2) := by
  classical
  by_cases h : RangeHistoryAdmissible P r
  · have hrm : r ≤ m := by
      rw [← h.2.2]
      simpa using P.range.finrank_le
    simpa only [h, true_and] using
      finite_range_sample_failure_charge m r h.1 hrm P h.2.1 h.2.2
        theta htheta b hb ell hell zeta hz hz1 mU hmesh hprecision
  · simp [uniformFiniteProbability, finiteEventSet, h]
    unfold dyadicValue
    positivity

theorem capped_range_failure_count {cap : ℕ} (start m r : ℕ)
    (P : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
    (anchor : FairBitTape cap)
    (theta : ℝ) (htheta : 0 < theta) (b : ℕ) (hb : 2 ≤ b)
    (ell : ℕ) (hell : 19 ≤ ell) (zeta : ℝ) (hz : 0 < zeta) (hz1 : zeta ≤ 1 / 4)
    (mU : ℕ) (hfit : start + (m * r) * (mU + mU) ≤ cap)
    (hmesh : 1 / ((2 ^ mU : ℕ) : ℝ) ≤ zeta * dyadicValue ell ^ 2 / 64)
    (hprecision : roundingUnit b ≤ zeta * dyadicValue ell /
      ((2 : ℝ) ^ 60 * ((ell : ℝ) + 1) ^ 2 *
        ((samplerSeriesCount ell zeta : ℝ) + 1) ^ 2)) :
    ((finiteEventSet (fun tape : FairBitTape cap =>
      (∀ j : Fin cap, j.val < start → tape j = anchor j) ∧
      RangeHistoryAdmissible P r ∧
        ¬ RangeSampleWitness m r b (samplerSeriesCount ell zeta) ell mU P zeta theta
          (segmentTape tape start ((m * r) * (mU + mU))))).card : ℝ) ≤
      (((m * r : ℕ) : ℝ) * (6 * dyadicValue ell + theta ^ 2)) *
        ((finiteEventSet (fun tape : FairBitTape cap =>
          ∀ j : Fin cap, j.val < start → tape j = anchor j)).card : ℝ) := by
  classical
  let E := fun bits : FairBitTape ((m * r) * (mU + mU)) =>
    RangeHistoryAdmissible P r ∧
      ¬ RangeSampleWitness m r b (samplerSeriesCount ell zeta) ell mU P zeta theta bits
  have hprob : uniformFiniteProbability E ≤
      ((m * r : ℕ) : ℝ) * (6 * dyadicValue ell + theta ^ 2) :=
    finite_admissible_range_failure_charge m r P theta htheta b hb ell hell zeta hz hz1 mU
      hmesh hprecision
  have hcount := segmentTape_conditional_failure_count start ((m * r) * (mU + mU))
    hfit anchor E _ hprob
  have heq (tape : FairBitTape cap) :
      (if ∀ j : Fin cap, j.val < start → tape j = anchor j then
        (if E (segmentTape tape start ((m * r) * (mU + mU))) then (1 : ℝ) else 0) else 0) =
      (if (∀ j : Fin cap, j.val < start → tape j = anchor j) ∧
        RangeHistoryAdmissible P r ∧
        ¬ RangeSampleWitness m r b (samplerSeriesCount ell zeta) ell mU P zeta theta
          (segmentTape tape start ((m * r) * (mU + mU))) then (1 : ℝ) else 0) := by
    split_ifs <;> simp_all [E]
  simp_rw [heq] at hcount
  rw [indicator_sum_eq_card, indicator_sum_eq_card] at hcount
  exact hcount

#print axioms finite_admissible_range_failure_charge
#print axioms capped_range_failure_count
end SchurFormal.Gaussian
