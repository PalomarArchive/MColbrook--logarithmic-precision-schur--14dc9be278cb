module

public import Schur.UniformQuantizedBits

public section

namespace SchurFormal.Quantization

open MeasureTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem measurable_quantizedBits (m : ℕ) : Measurable (quantizedBits m) :=
  (measurable_of_countable (bitsFromIndex m)).comp (measurable_leftIndex (2 ^ m))

@[expose] noncomputable def fairBitMeasure (m : ℕ) : Measure (FairBitTape m) :=
  uniform01.map (quantizedBits m)

theorem fairBitMeasure_event (m : ℕ) (P : FairBitTape m → Prop) :
    fairBitMeasure m {bits | P bits} =
      ((finiteEventSet P).card : ENNReal) * ENNReal.ofReal (1 / ((2 ^ m : ℕ) : ℝ)) := by
  rw [fairBitMeasure, Measure.map_apply (measurable_quantizedBits m)
    (Set.to_countable {bits : FairBitTape m | P bits}).measurableSet]
  exact quantizedBits_event_measure m P

theorem fairBitMeasure_univ (m : ℕ) : fairBitMeasure m Set.univ = 1 := by
  rw [fairBitMeasure, Measure.map_apply (measurable_quantizedBits m) MeasurableSet.univ]
  simpa only [Set.preimage_univ] using uniform01_univ

instance fairBitMeasure_probability (m : ℕ) : IsProbabilityMeasure (fairBitMeasure m) :=
  ⟨fairBitMeasure_univ m⟩

theorem fairBitMeasure_event_toReal (m : ℕ) (P : FairBitTape m → Prop) :
    (fairBitMeasure m {bits | P bits}).toReal = uniformFiniteProbability P := by
  rw [fairBitMeasure_event]
  have hpos : 0 ≤ 1 / ((2 ^ m : ℕ) : ℝ) := by positivity
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpos, uniformFiniteProbability,
    fairBitTape_card, div_eq_mul_inv]

end SchurFormal.Quantization
