module

public import Schur.FairBitArrays

public section
namespace SchurFormal.Quantization
open MeasureTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem finite_uniform_equiv {A B : Type*} [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    (mu : Measure A) (nu : Measure B) [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (e : A ≃ B)
    (ha : ∀ a, (mu {a}).toReal = 1 / (Fintype.card A : ℝ))
    (hb : ∀ b, (nu {b}).toReal = 1 / (Fintype.card B : ℝ)) :
    mu.map e = nu := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_of_countable e) (measurableSet_singleton b)]
  have hs : e ⁻¹' {b} = {e.symm b} := by
    ext a
    constructor
    · intro h
      change e a = b at h
      change a = e.symm b
      simpa using congrArg e.symm h
    · intro h
      change e a = b
      change a = e.symm b at h
      simp [h]
  rw [hs, ← ENNReal.ofReal_toReal (measure_ne_top mu {e.symm b}),
    ← ENNReal.ofReal_toReal (measure_ne_top nu {b}), ha, hb,
    Fintype.card_congr e]

theorem fairBitMeasure_atom_toReal (m : ℕ) (bits : FairBitTape m) :
    (fairBitMeasure m {bits}).toReal = 1 / (Fintype.card (FairBitTape m) : ℝ) := by
  rw [fairBitMeasure_singleton, fairBitTape_card]
  exact ENNReal.toReal_ofReal (by positivity)

theorem wordArray_pack_law (K m : ℕ) :
    (wordArrayMeasure (fun _ : Fin K => m)).map (bitTapeChunks K m).symm =
      fairBitMeasure (K * m) := by
  apply finite_uniform_equiv
  · exact wordArrayMeasure_singleton_toReal _
  · exact fairBitMeasure_atom_toReal _

theorem fairBitProduct_atom_toReal (a b : ℕ) (packet : FairBitTape a × FairBitTape b) :
    ((fairBitMeasure a).prod (fairBitMeasure b) {packet}).toReal =
      1 / (Fintype.card (FairBitTape a × FairBitTape b) : ℝ) := by
  have hs : ({packet} : Set (FairBitTape a × FairBitTape b)) =
      {packet.1} ×ˢ {packet.2} := by
    ext x
    simp [Prod.ext_iff]
  rw [hs, Measure.prod_prod, ENNReal.toReal_mul,
    fairBitMeasure_atom_toReal, fairBitMeasure_atom_toReal]
  simp [Fintype.card_prod, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]

theorem bitTapeSplit_law (a b : ℕ) :
    (fairBitMeasure (a + b)).map (bitTapeSplit a b) =
      (fairBitMeasure a).prod (fairBitMeasure b) := by
  apply finite_uniform_equiv
  · exact fairBitMeasure_atom_toReal _
  · exact fairBitProduct_atom_toReal _ _

theorem bitTapeConcatenate_law (a b : ℕ) :
    ((fairBitMeasure a).prod (fairBitMeasure b)).map (bitTapeSplit a b).symm =
      fairBitMeasure (a + b) := by
  apply finite_uniform_equiv
  · exact fairBitProduct_atom_toReal _ _
  · exact fairBitMeasure_atom_toReal _

theorem quantizedWordArray_pack_law (K m : ℕ) :
    (Measure.pi (fun _ : Fin K => uniform01)).map
      (fun u => (bitTapeChunks K m).symm (quantizedWordArray (fun _ : Fin K => m) u)) =
      fairBitMeasure (K * m) := by
  change (Measure.pi (fun _ : Fin K => uniform01)).map
    ((bitTapeChunks K m).symm ∘ quantizedWordArray (fun _ : Fin K => m)) = _
  rw [← Measure.map_map (measurable_of_countable (bitTapeChunks K m).symm)
    (quantizedWordArray_measurable _), quantizedWordArray_law, wordArray_pack_law]

end SchurFormal.Quantization
