module
public import Schur.GaussianCouplingRadius
public import Schur.GaussianCouplingRows
public import Schur.GaussianCouplingPacket
public import Schur.GaussianConfidenceRegularization
public import Schur.FiniteProbabilityCoupling
public import Schur.MatrixEntrySharp

/-! A genuine finite-prefix success event for the initial perturbation.
All ideal witnesses are existential, so no measurable spectral selector is needed. -/

public section
namespace SchurFormal.Gaussian
open MeasureTheory SchurFormal.Quantization
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

@[expose] def InitialSampleWitness (n b J ell m : ℕ)
    (A : Matrix (Fin n) (Fin n) ℂ) (gamma zeta t r : ℝ)
    (bits : FairBitTape ((n * n) * (m + m))) : Prop :=
  ∃ rows : Fin n → EuclideanSpace ℂ (Fin n),
    (∀ k : Fin (n * n), ∃ z : ℂ,
      sampleGaussianArray (n * n) b J ell m bits k = some z ∧
        ‖z - rowEntryArrayEquiv n rows k‖ ≤ zeta) ∧
    (∀ i j, ‖(rows i).ofLp j‖ ≤ (Nat.ceil (Real.sqrt (ell : ℝ)) : ℝ)) ∧
    spectralNorm (matrixFromRows A (gamma / Real.sqrt (n : ℝ)) rows) ≤ 2 ∧
    HasSeparatedConditionedSimpleBasis
      (matrixFromRows A (gamma / Real.sqrt (n : ℝ)) rows) t r

theorem bounded_entries_regularization_norm {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (rows : Fin n → EuclideanSpace ℂ (Fin n))
    (gamma W : ℝ) (hA : spectralNorm A ≤ 1) (hg : 0 ≤ gamma) (hW : 0 ≤ W)
    (hentry : ∀ i j, ‖(rows i).ofLp j‖ ≤ W)
    (hamplitude : gamma * ((n : ℝ) * W) ≤ 1) :
    spectralNorm (matrixFromRows A (gamma / Real.sqrt (n : ℝ)) rows) ≤ 2 := by
  let G : Matrix (Fin n) (Fin n) ℂ := fun i j => (rows i).ofLp j
  have hG : spectralNorm G ≤ (n : ℝ) * W :=
    spectralNorm_le_card_mul_entry_bound G W hW hentry
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : 1 ≤ Real.sqrt (n : ℝ) := Real.one_le_sqrt.mpr hn1
  have hcoef : 0 ≤ gamma / Real.sqrt (n : ℝ) := div_nonneg hg (Real.sqrt_nonneg _)
  have hcoefg : gamma / Real.sqrt (n : ℝ) ≤ gamma := div_le_self hg hs1
  have hnoise : (gamma / Real.sqrt (n : ℝ)) * spectralNorm G ≤ 1 := by
    calc
      _ ≤ (gamma / Real.sqrt (n : ℝ)) * ((n : ℝ) * W) :=
        mul_le_mul_of_nonneg_left hG hcoef
      _ ≤ gamma * ((n : ℝ) * W) :=
        mul_le_mul_of_nonneg_right hcoefg (by positivity)
      _ ≤ 1 := hamplitude
  have hM : matrixFromRows A (gamma / Real.sqrt (n : ℝ)) rows =
      A + (((gamma / Real.sqrt (n : ℝ) : ℝ) : ℂ) • G) := by
    ext i j
    simp [matrixFromRows, G]
  rw [hM]
  have ht := spectralNorm_add_le A (((gamma / Real.sqrt (n : ℝ) : ℝ) : ℂ) • G)
  rw [spectralNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hcoef] at ht
  linarith

theorem initialGaussian_coupling_data (n : ℕ) (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : spectralNorm A ≤ 1)
    (gamma : ℝ) (hg : 0 ≤ gamma) (b : ℕ) (hb : 2 ≤ b)
    (ell : ℕ) (hell : 19 ≤ ell) (zeta : ℝ) (hz : 0 < zeta) (hz1 : zeta ≤ 1 / 4)
    (m : ℕ) (u : Fin (n * n) → ℝ × ℝ)
    (hu : ∀ k, (u k).1 ∈ Set.Ioo 0 1 ∧ (u k).2 ∈ Set.Ioo 0 1)
    (hgood : ¬ ∃ k, (u k).1 ∈ continuousRadialBad (dyadicValue ell))
    (hamplitude : gamma * ((n : ℝ) * (Nat.ceil (Real.sqrt (ell : ℝ)) : ℝ)) ≤ 1)
    (hmesh : 1 / ((2 ^ m : ℕ) : ℝ) ≤ zeta * dyadicValue ell ^ 2 / 64)
    (hprecision : roundingUnit b ≤ zeta * dyadicValue ell /
      ((2 : ℝ) ^ 60 * ((ell : ℝ) + 1) ^ 2 *
        ((samplerSeriesCount ell zeta : ℝ) + 1) ^ 2)) :
    (∀ k : Fin (n * n), ∃ z : ℂ,
      sampleGaussianArray (n * n) b (samplerSeriesCount ell zeta) ell m
        (gaussianBits (n * n) m u) k = some z ∧
      ‖z - rowEntryArrayEquiv n (idealGaussianRows n u) k‖ ≤ zeta) ∧
    (∀ i j, ‖(idealGaussianRows n u i).ofLp j‖ ≤
      (Nat.ceil (Real.sqrt (ell : ℝ)) : ℝ)) ∧
    spectralNorm (matrixFromRows A (gamma / Real.sqrt (n : ℝ)) (idealGaussianRows n u)) ≤ 2 := by
  have hlo (k : Fin (n * n)) : 3 * dyadicValue ell ≤ (u k).1 :=
    le_of_not_gt (fun h => hgood ⟨k, Or.inl h⟩)
  have hhi (k : Fin (n * n)) : (u k).1 ≤ 1 - 3 * dyadicValue ell :=
    le_of_not_gt (fun h => hgood ⟨k, Or.inr h⟩)
  have hc := sampleGaussianArray_coupled (n * n) b hb ell hell zeta hz hz1 m u hu hlo hhi
    hmesh hprecision
  have he (i j : Fin n) : ‖(idealGaussianRows n u i).ofLp j‖ ≤
      (Nat.ceil (Real.sqrt (ell : ℝ)) : ℝ) := by
    obtain ⟨z, hsome, herr, hnorm⟩ := hc (finProdFinEquiv (i, j))
    exact hnorm
  refine ⟨?_, he, bounded_entries_regularization_norm hn A (idealGaussianRows n u)
    gamma _ hA hg (by positivity) he hamplitude⟩
  intro k
  obtain ⟨z, hsome, herr, hnorm⟩ := hc k
  refine ⟨z, hsome, ?_⟩
  rwa [idealGaussianRows_entry]

theorem gaussianBits_measurable (K m : ℕ) : Measurable (gaussianBits K m) :=
  (measurable_of_countable (bitTapeChunks K (m + m)).symm).comp
    (measurable_quantizedPairs K m)

theorem finite_initial_sample_failure (n : ℕ) (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : spectralNorm A ≤ 1)
    (gamma beta : ℝ) (hg : 0 < gamma) (hg1 : gamma ≤ 1)
    (hbeta : 0 < beta) (hbeta1 : beta ≤ 1) (b : ℕ) (hb : 2 ≤ b)
    (ell : ℕ) (hell : 19 ≤ ell) (zeta : ℝ) (hz : 0 < zeta) (hz1 : zeta ≤ 1 / 4)
    (m : ℕ)
    (hamplitude : gamma * ((n : ℝ) * (Nat.ceil (Real.sqrt (ell : ℝ)) : ℝ)) ≤ 1)
    (hmesh : 1 / ((2 ^ m : ℕ) : ℝ) ≤ zeta * dyadicValue ell ^ 2 / 64)
    (hprecision : roundingUnit b ≤ zeta * dyadicValue ell /
      ((2 : ℝ) ^ 60 * ((ell : ℝ) + 1) ^ 2 *
        ((samplerSeriesCount ell zeta : ℝ) + 1) ^ 2)) :
    uniformFiniteProbability (fun bits =>
      ¬ InitialSampleWitness n b (samplerSeriesCount ell zeta) ell m A gamma zeta
        (confidenceCondition n gamma beta) (confidenceGap n gamma beta) bits) ≤
      5 * beta + 6 * (n : ℝ) ^ 2 * dyadicValue ell := by
  let mu := Measure.pi (fun _ : Fin (n * n) => uniform01.prod uniform01)
  let t := confidenceCondition n gamma beta
  let r := confidenceGap n gamma beta
  let R : Set (Fin (n * n) → ℝ × ℝ) :=
    {u | ∃ k, (u k).1 ∈ continuousRadialBad (dyadicValue ell)}
  let B : Set (Fin n → EuclideanSpace ℂ (Fin n)) :=
    {rows | spectralNorm (matrixFromRows A (gamma / Real.sqrt (n : ℝ)) rows) ≤ 2 ∧
      ¬ HasSeparatedConditionedSimpleBasis
        (matrixFromRows A (gamma / Real.sqrt (n : ℝ)) rows) t r}
  let P := InitialSampleWitness n b (samplerSeriesCount ell zeta) ell m A gamma zeta t r
  have hcover : {u | ¬ P (gaussianBits (n * n) m u)} ≤ᵐ[mu]
      R ∪ (idealGaussianRows n ⁻¹' B) := by
    filter_upwards [uniformPairs_support_ae (n * n)] with u hu
    intro hp
    by_cases hrad : ∃ k, (u k).1 ∈ continuousRadialBad (dyadicValue ell)
    · exact Or.inl hrad
    · obtain ⟨hsample, hentry, hnorm⟩ := initialGaussian_coupling_data n hn A hA gamma hg.le
        b hb ell hell zeta hz hz1 m u hu hrad hamplitude hmesh hprecision
      by_cases hsep : HasSeparatedConditionedSimpleBasis
          (matrixFromRows A (gamma / Real.sqrt (n : ℝ)) (idealGaussianRows n u)) t r
      · exact (hp ⟨idealGaussianRows n u, hsample, hentry, hnorm, hsep⟩).elim
      · exact Or.inr ⟨hnorm, hsep⟩
  have hB : mu (idealGaussianRows n ⁻¹' B) ≤ ENNReal.ofReal (5 * beta) := by
    calc
      _ ≤ (mu.map (idealGaussianRows n)) B :=
        Measure.le_map_apply (idealGaussianRows_measurable n).aemeasurable B
      _ = (Measure.pi (fun _ : Fin n => properVectorGaussian n)) B := by
        rw [idealGaussianRows_law]
      _ ≤ _ := properGaussian_concrete_regularization_tail n hn A gamma beta hg hg1 hbeta hbeta1
  have hR : mu R ≤ ENNReal.ofReal (6 * ((n * n : ℕ) : ℝ) * dyadicValue ell) :=
    anyContinuousRadialBad_measure (n * n) (dyadicValue ell) (by
      unfold dyadicValue
      positivity)
  apply finiteCoupling_event_le mu ((n * n) * (m + m)) (gaussianBits (n * n) m)
    (gaussianBits_measurable _ _) (gaussianBits_law _ _) (fun bits => ¬ P bits)
    (5 * beta + 6 * (n : ℝ) ^ 2 * dyadicValue ell) (by
      unfold dyadicValue
      positivity)
  calc
    _ ≤ mu (R ∪ (idealGaussianRows n ⁻¹' B)) := measure_mono_ae hcover
    _ ≤ mu R + mu (idealGaussianRows n ⁻¹' B) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (6 * ((n * n : ℕ) : ℝ) * dyadicValue ell) +
        ENNReal.ofReal (5 * beta) := add_le_add hR hB
    _ = _ := by
      rw [← ENNReal.ofReal_add (by unfold dyadicValue; positivity) (by positivity)]
      congr 1
      push_cast
      ring

#print axioms bounded_entries_regularization_norm
#print axioms initialGaussian_coupling_data
#print axioms gaussianBits_measurable
#print axioms finite_initial_sample_failure
end SchurFormal.Gaussian
