module

public import Schur.UniformQuantizationEvents
public import Schur.GridBitSampling

public section

namespace SchurFormal.Quantization

open MeasureTheory
open SchurFormal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem index_predicate_measurable (M : ℕ) (P : ℕ → Prop) :
    MeasurableSet {u | P (leftIndex M u)} := by
  exact (Set.to_countable {j : ℕ | P j}).measurableSet.preimage (measurable_leftIndex M)

theorem quantization_predicate_measure {M : ℕ} (hM : 0 < M) (P : ℕ → Prop)
    [DecidablePred P] :
    uniform01 {u | P (leftIndex M u)} =
      (((Finset.range M).filter P).card : ENNReal) * ENNReal.ofReal (1 / (M : ℝ)) := by
  classical
  let s := (Finset.range M).filter P
  have heq : {u | P (leftIndex M u)} ∩ Set.Ioo 0 1 =
      {u | leftIndex M u ∈ s} ∩ Set.Ioo 0 1 := by
    ext u
    constructor
    · intro hu
      have hpu : P (leftIndex M u) := hu.1
      refine ⟨?_, hu.2⟩
      change leftIndex M u ∈ (Finset.range M).filter P
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (leftIndex_lt hM hu.2), hpu⟩
    · intro hu
      have hsu : leftIndex M u ∈ (Finset.range M).filter P := hu.1
      exact ⟨(Finset.mem_filter.mp hsu).2, hu.2⟩
  have hmeasure : uniform01 {u | P (leftIndex M u)} = uniform01 {u | leftIndex M u ∈ s} := by
    rw [uniform01, Measure.restrict_apply (index_predicate_measurable M P),
      Measure.restrict_apply (index_predicate_measurable M (fun j => j ∈ s)), heq]
  rw [hmeasure, quantization_finite_event_measure hM s
    (fun j hj => Finset.mem_range.mp (Finset.mem_filter.mp hj).1)]

@[expose] def bitsFromIndex (m j : ℕ) : FairBitTape m :=
  bitsOfWord ⟨j % 2 ^ m, Nat.mod_lt _ (by positivity)⟩

@[expose] noncomputable def quantizedBits (m : ℕ) (u : ℝ) : FairBitTape m :=
  bitsFromIndex m (leftIndex (2 ^ m) u)

theorem wordOfBits_bitsFromIndex (m j : ℕ) (hj : j < 2 ^ m) :
    (wordOfBits (bitsFromIndex m j)).val = j := by
  simp [bitsFromIndex, wordOfBits_bitsOfWord, Nat.mod_eq_of_lt hj]

theorem bitsFromIndex_wordOfBits (m : ℕ) (bits : FairBitTape m) :
    bitsFromIndex m (wordOfBits bits).val = bits := by
  have hword : (⟨(wordOfBits bits).val % 2 ^ m,
      Nat.mod_lt _ (by positivity)⟩ : Fin (2 ^ m)) = wordOfBits bits := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt (wordOfBits bits).isLt
  simp only [bitsFromIndex, hword, bitsOfWord_wordOfBits]

theorem bitsFromIndex_filter_card (m : ℕ) (P : FairBitTape m → Prop) [DecidablePred P] :
    ((Finset.range (2 ^ m)).filter (fun j => P (bitsFromIndex m j))).card =
      (finiteEventSet P).card := by
  classical
  apply Finset.card_bij (fun j _ => bitsFromIndex m j)
  · intro j hj
    exact (mem_finiteEventSet _ _).mpr (Finset.mem_filter.mp hj).2
  · intro j hj k hk heq
    have hjlt := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hklt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
    have hword := congrArg (fun t : FairBitTape m => (wordOfBits t).val) heq
    simpa only [wordOfBits_bitsFromIndex m j hjlt, wordOfBits_bitsFromIndex m k hklt] using hword
  · intro bits hbits
    refine ⟨(wordOfBits bits).val, ?_, bitsFromIndex_wordOfBits m bits⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (wordOfBits bits).isLt,
      by simpa only [bitsFromIndex_wordOfBits] using (mem_finiteEventSet _ _).mp hbits⟩

theorem quantizedBits_event_measure (m : ℕ) (P : FairBitTape m → Prop) :
    uniform01 {u | P (quantizedBits m u)} =
      ((finiteEventSet P).card : ENNReal) * ENNReal.ofReal (1 / ((2 ^ m : ℕ) : ℝ)) := by
  classical
  change uniform01 {u | (fun j => P (bitsFromIndex m j)) (leftIndex (2 ^ m) u)} = _
  rw [quantization_predicate_measure (M := 2 ^ m) (by positivity)
    (fun j => P (bitsFromIndex m j)), bitsFromIndex_filter_card m P]

theorem quantizedBits_word_index (m : ℕ) (u : ℝ) (hu : u ∈ Set.Ioo 0 1) :
    (wordOfBits (quantizedBits m u)).val = leftIndex (2 ^ m) u :=
  wordOfBits_bitsFromIndex m _ (leftIndex_lt (by positivity) hu)

end SchurFormal.Quantization
