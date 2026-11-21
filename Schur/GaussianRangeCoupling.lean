module
public import Schur.GaussianCouplingColumns
public import Schur.GaussianCouplingRadius
public import Schur.GaussianCouplingPacket
public import Schur.GaussianInitialCoupling

/-! Conditional finite range extraction at a fixed previous history.
The ideal-column witness is local to this draw, with no conditioning on acceptance. -/

public section
namespace SchurFormal.Gaussian
open MeasureTheory SchurFormal.Quantization
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

@[expose] def RangeSampleWitness (m r b J ell mU : ℕ)
    (P : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
    (zeta theta : ℝ) (bits : FairBitTape ((m * r) * (mU + mU))) : Prop :=
  ∃ cols : Fin r → EuclideanSpace ℂ (Fin m),
    (∀ k : Fin (m * r), ∃ z : ℂ,
      sampleGaussianArray (m * r) b J ell mU bits k = some z ∧
        ‖z - columnEntryArrayEquiv m r cols k‖ ≤ zeta) ∧
    (∀ i j, ‖(cols j).ofLp i‖ ≤ (Nat.ceil (Real.sqrt (ell : ℝ)) : ℝ)) ∧
    cols ∉ rangeBadEvent P 1 theta

theorem rangeSampleWitness_unit_lower {m r b J ell mU : ℕ}
    (P : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
    (zeta theta : ℝ) (bits : FairBitTape ((m * r) * (mU + mU)))
    (h : RangeSampleWitness m r b J ell mU P zeta theta bits) :
    ∃ cols : Fin r → EuclideanSpace ℂ (Fin m),
      (∀ k : Fin (m * r), ∃ z : ℂ,
        sampleGaussianArray (m * r) b J ell mU bits k = some z ∧
          ‖z - columnEntryArrayEquiv m r cols k‖ ≤ zeta) ∧
      (∀ i j, ‖(cols j).ofLp i‖ ≤ (Nat.ceil (Real.sqrt (ell : ℝ)) : ℝ)) ∧
      ∀ v : EuclideanSpace ℂ (Fin r), ‖v‖ = 1 →
        theta ≤ ‖∑ j : Fin r, v.ofLp j • P (cols j)‖ := by
  obtain ⟨cols, hs, he, hb⟩ := h
  refine ⟨cols, hs, he, ?_⟩
  intro v hv
  apply le_of_not_gt
  intro hsmall
  apply hb
  exact ⟨v, hv, by simpa only [projectedColumns, Complex.ofReal_one, one_smul] using hsmall⟩

theorem finite_range_sample_failure (m r : ℕ) (hr : 0 < r)
    (P : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
    (hP : P.comp P = P) (hfin : Module.finrank ℂ P.range = r)
    (theta : ℝ) (htheta : 0 < theta) (b : ℕ) (hb : 2 ≤ b)
    (ell : ℕ) (hell : 19 ≤ ell) (zeta : ℝ) (hz : 0 < zeta) (hz1 : zeta ≤ 1 / 4)
    (mU : ℕ)
    (hmesh : 1 / ((2 ^ mU : ℕ) : ℝ) ≤ zeta * dyadicValue ell ^ 2 / 64)
    (hprecision : roundingUnit b ≤ zeta * dyadicValue ell /
      ((2 : ℝ) ^ 60 * ((ell : ℝ) + 1) ^ 2 *
        ((samplerSeriesCount ell zeta : ℝ) + 1) ^ 2)) :
    uniformFiniteProbability (fun bits =>
      ¬ RangeSampleWitness m r b (samplerSeriesCount ell zeta) ell mU P zeta theta bits) ≤
      6 * (m : ℝ) * (r : ℝ) * dyadicValue ell + (r : ℝ) ^ 2 * theta ^ 2 := by
  let mu := Measure.pi (fun _ : Fin (m * r) => uniform01.prod uniform01)
  let R : Set (Fin (m * r) → ℝ × ℝ) :=
    {u | ∃ k, (u k).1 ∈ continuousRadialBad (dyadicValue ell)}
  let Good := RangeSampleWitness m r b (samplerSeriesCount ell zeta) ell mU P zeta theta
  have hcover : {u | ¬ Good (gaussianBits (m * r) mU u)} ≤ᵐ[mu]
      R ∪ (idealGaussianColumns m r ⁻¹' rangeBadEvent P 1 theta) := by
    filter_upwards [uniformPairs_support_ae (m * r)] with u hu
    intro hbad
    by_cases hrad : ∃ k, (u k).1 ∈ continuousRadialBad (dyadicValue ell)
    · exact Or.inl hrad
    · have hlo (k : Fin (m * r)) : 3 * dyadicValue ell ≤ (u k).1 :=
        le_of_not_gt (fun h => hrad ⟨k, Or.inl h⟩)
      have hhi (k : Fin (m * r)) : (u k).1 ≤ 1 - 3 * dyadicValue ell :=
        le_of_not_gt (fun h => hrad ⟨k, Or.inr h⟩)
      have hc := sampleGaussianArray_coupled (m * r) b hb ell hell zeta hz hz1 mU u
        hu hlo hhi hmesh hprecision
      by_cases hevent : idealGaussianColumns m r u ∈ rangeBadEvent P 1 theta
      · exact Or.inr hevent
      · apply False.elim
        apply hbad
        refine ⟨idealGaussianColumns m r u, ?_, ?_, hevent⟩
        · intro k
          obtain ⟨z, hsome, herr, hnorm⟩ := hc k
          refine ⟨z, hsome, ?_⟩
          rwa [idealGaussianColumns_entry]
        · intro i j
          obtain ⟨z, hsome, herr, hnorm⟩ := hc (finProdFinEquiv (i, j))
          exact hnorm
  have hR : mu R ≤ ENNReal.ofReal (6 * ((m * r : ℕ) : ℝ) * dyadicValue ell) :=
    anyContinuousRadialBad_measure (m * r) (dyadicValue ell) (by
      unfold dyadicValue
      positivity)
  have hB : mu (idealGaussianColumns m r ⁻¹' rangeBadEvent P 1 theta) ≤
      ENNReal.ofReal ((r : ℝ) ^ 2 * theta ^ 2) := by
    calc
      _ ≤ (mu.map (idealGaussianColumns m r)) (rangeBadEvent P 1 theta) :=
        Measure.le_map_apply (idealGaussianColumns_measurable m r).aemeasurable _
      _ = (Measure.pi (fun _ : Fin r => properVectorGaussian m)) (rangeBadEvent P 1 theta) := by
        rw [idealGaussianColumns_law]
      _ ≤ _ := properGaussian_rangeBadEvent_probability hr P hP hfin theta htheta
  apply finiteCoupling_event_le mu ((m * r) * (mU + mU)) (gaussianBits (m * r) mU)
    (gaussianBits_measurable _ _) (gaussianBits_law _ _) (fun bits => ¬ Good bits)
    (6 * (m : ℝ) * (r : ℝ) * dyadicValue ell + (r : ℝ) ^ 2 * theta ^ 2) (by
      unfold dyadicValue
      positivity)
  calc
    _ ≤ mu (R ∪ (idealGaussianColumns m r ⁻¹' rangeBadEvent P 1 theta)) :=
      measure_mono_ae hcover
    _ ≤ mu R + mu (idealGaussianColumns m r ⁻¹' rangeBadEvent P 1 theta) :=
      measure_union_le _ _
    _ ≤ ENNReal.ofReal (6 * ((m * r : ℕ) : ℝ) * dyadicValue ell) +
        ENNReal.ofReal ((r : ℝ) ^ 2 * theta ^ 2) := add_le_add hR hB
    _ = _ := by
      rw [← ENNReal.ofReal_add (by unfold dyadicValue; positivity) (by positivity)]
      congr 1
      push_cast
      ring

theorem finite_range_sample_failure_charge (m r : ℕ) (hr : 0 < r) (hrm : r ≤ m)
    (P : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
    (hP : P.comp P = P) (hfin : Module.finrank ℂ P.range = r)
    (theta : ℝ) (htheta : 0 < theta) (b : ℕ) (hb : 2 ≤ b)
    (ell : ℕ) (hell : 19 ≤ ell) (zeta : ℝ) (hz : 0 < zeta) (hz1 : zeta ≤ 1 / 4)
    (mU : ℕ)
    (hmesh : 1 / ((2 ^ mU : ℕ) : ℝ) ≤ zeta * dyadicValue ell ^ 2 / 64)
    (hprecision : roundingUnit b ≤ zeta * dyadicValue ell /
      ((2 : ℝ) ^ 60 * ((ell : ℝ) + 1) ^ 2 *
        ((samplerSeriesCount ell zeta : ℝ) + 1) ^ 2)) :
    uniformFiniteProbability (fun bits =>
      ¬ RangeSampleWitness m r b (samplerSeriesCount ell zeta) ell mU P zeta theta bits) ≤
      ((m * r : ℕ) : ℝ) * (6 * dyadicValue ell + theta ^ 2) := by
  have h := finite_range_sample_failure m r hr P hP hfin theta htheta b hb ell hell zeta hz hz1 mU
    hmesh hprecision
  have hrmR : (r : ℝ) ≤ m := by exact_mod_cast hrm
  have hsq : (r : ℝ) ^ 2 * theta ^ 2 ≤ (m : ℝ) * (r : ℝ) * theta ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_right hrmR
      (mul_nonneg (Nat.cast_nonneg r) (sq_nonneg theta))]
  exact h.trans (by push_cast; nlinarith)

#print axioms rangeSampleWitness_unit_lower
#print axioms finite_range_sample_failure
#print axioms finite_range_sample_failure_charge
end SchurFormal.Gaussian
