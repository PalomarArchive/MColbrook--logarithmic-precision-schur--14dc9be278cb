module

public import Schur.FairBitEquivalences
public import Schur.GaussianBoxMuller

public section
namespace SchurFormal.Quantization
open MeasureTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def quantizedPair (m : ℕ) (u : ℝ × ℝ) : FairBitTape (m + m) :=
  (bitTapeSplit m m).symm (quantizedBits m u.1, quantizedBits m u.2)

theorem measurable_quantizedPair (m : ℕ) : Measurable (quantizedPair m) := by
  exact (measurable_of_countable (bitTapeSplit m m).symm).comp
    (((measurable_quantizedBits m).comp measurable_fst).prodMk
      ((measurable_quantizedBits m).comp measurable_snd))

theorem quantizedPair_law (m : ℕ) :
    (uniform01.prod uniform01).map (quantizedPair m) = fairBitMeasure (m + m) := by
  change (uniform01.prod uniform01).map
    ((bitTapeSplit m m).symm ∘ Prod.map (quantizedBits m) (quantizedBits m)) = _
  rw [← Measure.map_map (measurable_of_countable (bitTapeSplit m m).symm)
    ((measurable_quantizedBits m).prodMap (measurable_quantizedBits m))]
  rw [← Measure.map_prod_map _ _ (measurable_quantizedBits m) (measurable_quantizedBits m)]
  exact bitTapeConcatenate_law m m

@[expose] noncomputable def quantizedPairs (K m : ℕ) (u : Fin K → ℝ × ℝ) :
    Fin K → FairBitTape (m + m) := fun i => quantizedPair m (u i)

theorem measurable_quantizedPairs (K m : ℕ) : Measurable (quantizedPairs K m) := by
  exact Measurable.of_eval (fun i => (measurable_quantizedPair m).comp (measurable_pi_apply i))

theorem quantizedPairs_law (K m : ℕ) :
    (Measure.pi (fun _ : Fin K => uniform01.prod uniform01)).map (quantizedPairs K m) =
      wordArrayMeasure (fun _ : Fin K => m + m) := by
  haveI : IsProbabilityMeasure ((uniform01.prod uniform01).map (quantizedPair m)) := by
    rw [quantizedPair_law]
    infer_instance
  have h := Measure.pi_map_pi
    (μ := fun _ : Fin K => uniform01.prod uniform01) (f := fun _ => quantizedPair m)
    (fun _ => (measurable_quantizedPair m).aemeasurable)
  simp_rw [quantizedPair_law] at h
  exact h

@[expose] noncomputable def gaussianBits (K m : ℕ) (u : Fin K → ℝ × ℝ) :
    FairBitTape (K * (m + m)) :=
  (bitTapeChunks K (m + m)).symm (quantizedPairs K m u)

theorem gaussianBits_law (K m : ℕ) :
    (Measure.pi (fun _ : Fin K => uniform01.prod uniform01)).map (gaussianBits K m) =
      fairBitMeasure (K * (m + m)) := by
  change (Measure.pi (fun _ : Fin K => uniform01.prod uniform01)).map
    ((bitTapeChunks K (m + m)).symm ∘ quantizedPairs K m) = _
  rw [← Measure.map_map (measurable_of_countable (bitTapeChunks K (m + m)).symm)
    (measurable_quantizedPairs K m), quantizedPairs_law, wordArray_pack_law]

theorem gaussianBits_radial (K m : ℕ) (u : Fin K → ℝ × ℝ) (i : Fin K) :
    (bitTapeSplit m m (bitTapeChunks K (m + m) (gaussianBits K m u) i)).1 =
      quantizedBits m (u i).1 := by
  simp [gaussianBits, quantizedPairs, quantizedPair]

theorem gaussianBits_angular (K m : ℕ) (u : Fin K → ℝ × ℝ) (i : Fin K) :
    (bitTapeSplit m m (bitTapeChunks K (m + m) (gaussianBits K m u) i)).2 =
      quantizedBits m (u i).2 := by
  simp [gaussianBits, quantizedPairs, quantizedPair]

theorem measurable_boxMuller : Measurable Gaussian.boxMuller := by
  unfold Gaussian.boxMuller Gaussian.unitRadius
  fun_prop

theorem boxMullerArray_law (K : ℕ) :
    (Measure.pi (fun _ : Fin K => uniform01.prod uniform01)).map
      (fun u i => Gaussian.boxMuller (u i)) =
        Measure.pi (fun _ : Fin K => Gaussian.complexGaussian 0 1) := by
  have hsingle : (uniform01.prod uniform01).map Gaussian.boxMuller =
      Gaussian.complexGaussian 0 1 := Gaussian.boxMuller_law
  haveI : IsProbabilityMeasure ((uniform01.prod uniform01).map Gaussian.boxMuller) := by
    rw [hsingle]
    infer_instance
  have h := Measure.pi_map_pi
    (μ := fun _ : Fin K => uniform01.prod uniform01) (f := fun _ => Gaussian.boxMuller)
    (fun _ => measurable_boxMuller.aemeasurable)
  simpa only [hsingle] using h

end SchurFormal.Quantization
