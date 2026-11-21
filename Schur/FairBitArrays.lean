module

public import Schur.FairBitMeasure
public import Schur.GaussianRows

public section

namespace SchurFormal.Quantization

open MeasureTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

instance uniform01_probability : IsProbabilityMeasure uniform01 := ⟨uniform01_univ⟩

@[expose] noncomputable def wordArrayMeasure {I : Type*} [Fintype I] (w : I → ℕ) :
    Measure (∀ i, FairBitTape (w i)) := Measure.pi (fun i => fairBitMeasure (w i))

instance wordArrayMeasure_probability {I : Type*} [Fintype I] (w : I → ℕ) :
    IsProbabilityMeasure (wordArrayMeasure w) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun i => fairBitMeasure (w i))))

@[expose] noncomputable def quantizedWordArray {I : Type*} (w : I → ℕ) (u : I → ℝ) :
    ∀ i, FairBitTape (w i) := fun i => quantizedBits (w i) (u i)

theorem quantizedWordArray_measurable {I : Type*} (w : I → ℕ) :
    Measurable (quantizedWordArray w) := by
  exact measurable_pi_lambda (fun i => (measurable_quantizedBits (w i)).comp (measurable_pi_apply i))

theorem quantizedWordArray_law {I : Type*} [Fintype I] (w : I → ℕ) :
    (Measure.pi (fun _ : I => uniform01)).map (quantizedWordArray w) = wordArrayMeasure w := by
  letI : ∀ i, IsProbabilityMeasure (Measure.map (quantizedBits (w i)) uniform01) :=
    fun i => fairBitMeasure_probability (w i)
  change (Measure.pi (fun _ : I => uniform01)).map
    (fun u i => quantizedBits (w i) (u i)) =
      Measure.pi (fun i => (uniform01.map (quantizedBits (w i))))
  exact Measure.pi_map_pi (fun i => (measurable_quantizedBits (w i)).aemeasurable)

theorem fairBitMeasure_singleton (m : ℕ) (bits : FairBitTape m) :
    fairBitMeasure m {bits} = ENNReal.ofReal (1 / ((2 ^ m : ℕ) : ℝ)) := by
  classical
  have hs : finiteEventSet (fun t : FairBitTape m => t = bits) = {bits} := by
    ext t
    simp
  change fairBitMeasure m {t | t = bits} = _
  rw [fairBitMeasure_event, hs]
  simp

theorem wordArrayMeasure_singleton {I : Type*} [Fintype I] (w : I → ℕ)
    (packet : ∀ i, FairBitTape (w i)) :
    wordArrayMeasure w {packet} =
      ∏ i, ENNReal.ofReal (1 / ((2 ^ w i : ℕ) : ℝ)) := by
  have hset : ({packet} : Set (∀ i, FairBitTape (w i))) = Set.univ.pi (fun i => {packet i}) := by
    ext x
    simp [funext_iff]
  rw [hset, wordArrayMeasure, Measure.pi_pi]
  simp only [fairBitMeasure_singleton]

theorem wordArrayMeasure_singleton_toReal {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℕ)
    (packet : ∀ i, FairBitTape (w i)) :
    (wordArrayMeasure w {packet}).toReal =
      1 / (Fintype.card (∀ i, FairBitTape (w i)) : ℝ) := by
  rw [wordArrayMeasure_singleton, ENNReal.toReal_prod]
  simp [Fintype.card_pi, fairBitTape_card, Finset.prod_inv_distrib, div_eq_mul_inv]

@[expose] def bitTapeChunks (K m : ℕ) : FairBitTape (K * m) ≃ (Fin K → FairBitTape m) :=
  (Equiv.arrowCongr (finProdFinEquiv.symm : Fin (K * m) ≃ Fin K × Fin m)
    (Equiv.refl Bool)).trans (Equiv.curry (Fin K) (Fin m) Bool)

theorem bitTapeChunks_apply (K m : ℕ) (tape : FairBitTape (K * m))
    (i : Fin K) (j : Fin m) :
    bitTapeChunks K m tape i j = tape (finProdFinEquiv (i, j)) := rfl

theorem bitTapeChunks_pack (K m : ℕ) (packets : Fin K → FairBitTape m)
    (i : Fin K) (j : Fin m) :
    (bitTapeChunks K m).symm packets (finProdFinEquiv (i, j)) = packets i j := by
  exact congrArg (fun p : Fin K → FairBitTape m => p i j)
    ((bitTapeChunks K m).apply_symm_apply packets)

end SchurFormal.Quantization
