module
public import Schur.FreshPacketCylinders
public import Schur.GaussianRangeCoupling

/-! The range failure charge on the literal fresh-bit cylinder of a fixed
previous history. The projector may depend arbitrarily on that history. -/

public section
namespace SchurFormal.Gaussian
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem conditional_range_sample_failure_count (l c m r : ℕ) (hr : 0 < r)
    (projector : FairBitTape l →
      (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)))
    (anchor : FairBitTape l)
    (hP : (projector anchor).comp (projector anchor) = projector anchor)
    (hfin : Module.finrank ℂ (projector anchor).range = r)
    (theta : ℝ) (htheta : 0 < theta) (b : ℕ) (hb : 2 ≤ b)
    (ell : ℕ) (hell : 19 ≤ ell) (zeta : ℝ) (hz : 0 < zeta) (hz1 : zeta ≤ 1 / 4)
    (mU : ℕ)
    (hmesh : 1 / ((2 ^ mU : ℕ) : ℝ) ≤ zeta * dyadicValue ell ^ 2 / 64)
    (hprecision : roundingUnit b ≤ zeta * dyadicValue ell /
      ((2 : ℝ) ^ 60 * ((ell : ℝ) + 1) ^ 2 *
        ((samplerSeriesCount ell zeta : ℝ) + 1) ^ 2)) :
    ((freshEventCylinder l ((m * r) * (mU + mU)) c anchor
      (fun earlier bits => ¬ RangeSampleWitness m r b (samplerSeriesCount ell zeta) ell mU
        (projector earlier) zeta theta bits)).card : ℝ) ≤
      (((m * r : ℕ) : ℝ) * (6 * dyadicValue ell + theta ^ 2)) *
        ((freshPrefixCylinder l ((m * r) * (mU + mU)) c anchor).card : ℝ) := by
  classical
  have hrm : r ≤ m := by
    rw [← hfin]
    simpa using
      (projector anchor).range.finrank_le
  apply freshPacket_conditional_failure_count l ((m * r) * (mU + mU)) c anchor
    (fun earlier bits => ¬ RangeSampleWitness m r b (samplerSeriesCount ell zeta) ell mU
      (projector earlier) zeta theta bits)
  exact finite_range_sample_failure_charge m r hr hrm (projector anchor) hP hfin theta htheta
    b hb ell hell zeta hz hz1 mU hmesh hprecision

@[expose] def RangeHistoryAdmissible {m : ℕ}
    (P : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)) (r : ℕ) : Prop :=
  0 < r ∧ P.comp P = P ∧ Module.finrank ℂ P.range = r

theorem conditional_admissible_range_failure_count (l c m r : ℕ)
    (projector : FairBitTape l →
      (EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m)))
    (anchor : FairBitTape l)
    (theta : ℝ) (htheta : 0 < theta) (b : ℕ) (hb : 2 ≤ b)
    (ell : ℕ) (hell : 19 ≤ ell) (zeta : ℝ) (hz : 0 < zeta) (hz1 : zeta ≤ 1 / 4)
    (mU : ℕ)
    (hmesh : 1 / ((2 ^ mU : ℕ) : ℝ) ≤ zeta * dyadicValue ell ^ 2 / 64)
    (hprecision : roundingUnit b ≤ zeta * dyadicValue ell /
      ((2 : ℝ) ^ 60 * ((ell : ℝ) + 1) ^ 2 *
        ((samplerSeriesCount ell zeta : ℝ) + 1) ^ 2)) :
    ((freshEventCylinder l ((m * r) * (mU + mU)) c anchor
      (fun earlier bits => RangeHistoryAdmissible (projector earlier) r ∧
        ¬ RangeSampleWitness m r b (samplerSeriesCount ell zeta) ell mU
          (projector earlier) zeta theta bits)).card : ℝ) ≤
      (((m * r : ℕ) : ℝ) * (6 * dyadicValue ell + theta ^ 2)) *
        ((freshPrefixCylinder l ((m * r) * (mU + mU)) c anchor).card : ℝ) := by
  classical
  apply freshPacket_conditional_failure_count l ((m * r) * (mU + mU)) c anchor
    (fun earlier bits => RangeHistoryAdmissible (projector earlier) r ∧
      ¬ RangeSampleWitness m r b (samplerSeriesCount ell zeta) ell mU
        (projector earlier) zeta theta bits)
  by_cases h : RangeHistoryAdmissible (projector anchor) r
  · have hrm : r ≤ m := by
      rw [← h.2.2]
      simpa using (projector anchor).range.finrank_le
    simpa only [h, true_and] using
      finite_range_sample_failure_charge m r h.1 hrm (projector anchor) h.2.1 h.2.2
        theta htheta b hb ell hell zeta hz hz1 mU hmesh hprecision
  · simp [uniformFiniteProbability, finiteEventSet, h]
    unfold dyadicValue
    positivity

#print axioms conditional_range_sample_failure_count
#print axioms conditional_admissible_range_failure_count
end SchurFormal.Gaussian
