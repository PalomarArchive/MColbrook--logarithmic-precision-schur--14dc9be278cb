module
public import Schur.AdaptiveWeightedHistory
public import Schur.GaussianRangeCoupling

/-! Exact fresh-packet cylinder counts for arbitrary previously observed bits.
The physical middle packet is neither permuted nor reused. -/

public section
namespace SchurFormal
set_option autoImplicit false

@[expose] def freshPacketFactor (a b c : ℕ) :
    FairBitTape (a + (b + c)) ≃ FairBitTape a × (FairBitTape b × FairBitTape c) :=
  (bitTapeSplit a (b + c)).trans
    ((Equiv.refl (FairBitTape a)).prodCongr (bitTapeSplit b c))

theorem freshPacketFactor_prefix (a b c : ℕ) (tape : FairBitTape (a + (b + c))) (i : Fin a) :
    (freshPacketFactor a b c tape).1 i = tape (Fin.castAdd (b + c) i) := rfl

theorem freshPacketFactor_packet (a b c : ℕ) (tape : FairBitTape (a + (b + c))) (i : Fin b) :
    (freshPacketFactor a b c tape).2.1 i = tape (Fin.natAdd a (Fin.castAdd c i)) := rfl

@[expose] noncomputable def freshPrefixCylinder (a b c : ℕ) (anchor : FairBitTape a) :
    Finset (FairBitTape (a + (b + c))) := by
  classical
  exact Finset.univ.filter (fun tape => (freshPacketFactor a b c tape).1 = anchor)

@[expose] noncomputable def freshEventCylinder (a b c : ℕ) (anchor : FairBitTape a)
    (E : FairBitTape a → FairBitTape b → Prop) :
    Finset (FairBitTape (a + (b + c))) := by
  classical
  exact Finset.univ.filter (fun tape =>
    (freshPacketFactor a b c tape).1 = anchor ∧ E anchor (freshPacketFactor a b c tape).2.1)

theorem freshEventCylinder_card (a b c : ℕ) (anchor : FairBitTape a)
    (E : FairBitTape a → FairBitTape b → Prop) :
    (freshEventCylinder a b c anchor E).card =
      (finiteEventSet (E anchor)).card * Fintype.card (FairBitTape c) := by
  classical
  let T := ({anchor} : Finset (FairBitTape a)).product
    ((finiteEventSet (E anchor)).product (Finset.univ : Finset (FairBitTape c)))
  have heq : (freshEventCylinder a b c anchor E).card = T.card := by
    unfold freshEventCylinder
    apply Finset.card_equiv (freshPacketFactor a b c)
    intro tape
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.product_eq_sprod, Finset.mem_product, Finset.mem_singleton,
      mem_finiteEventSet, and_true]
  rw [heq]
  simp [T]

theorem freshPrefixCylinder_card (a b c : ℕ) (anchor : FairBitTape a) :
    (freshPrefixCylinder a b c anchor).card =
      Fintype.card (FairBitTape b) * Fintype.card (FairBitTape c) := by
  classical
  have heq : freshPrefixCylinder a b c anchor =
      freshEventCylinder a b c anchor (fun _ _ => True) := by
    ext tape
    simp [freshPrefixCylinder, freshEventCylinder]
  rw [heq, freshEventCylinder_card]
  simp [finiteEventSet]

theorem freshPrefixCylinder_card_pos (a b c : ℕ) (anchor : FairBitTape a) :
    0 < (freshPrefixCylinder a b c anchor).card := by
  rw [freshPrefixCylinder_card, fairBitTape_card, fairBitTape_card]
  positivity

@[expose] noncomputable def conditionalFreshPacketProbability (a b c : ℕ)
    (anchor : FairBitTape a) (E : FairBitTape a → FairBitTape b → Prop) : ℝ :=
  ((freshEventCylinder a b c anchor E).card : ℝ) /
    ((freshPrefixCylinder a b c anchor).card : ℝ)

theorem conditionalFreshPacketProbability_eq (a b c : ℕ) (anchor : FairBitTape a)
    (E : FairBitTape a → FairBitTape b → Prop) :
    conditionalFreshPacketProbability a b c anchor E = uniformFiniteProbability (E anchor) := by
  have htail : (0 : ℝ) < Fintype.card (FairBitTape c) := Nat.cast_pos.mpr Fintype.card_pos
  unfold conditionalFreshPacketProbability uniformFiniteProbability
  rw [freshEventCylinder_card, freshPrefixCylinder_card]
  simp only [Nat.cast_mul]
  exact mul_div_mul_right _ _ htail.ne'

theorem freshPacket_conditional_failure_count (a b c : ℕ) (anchor : FairBitTape a)
    (E : FairBitTape a → FairBitTape b → Prop) (q : ℝ)
    (hE : uniformFiniteProbability (E anchor) ≤ q) :
    ((freshEventCylinder a b c anchor E).card : ℝ) ≤
      q * ((freshPrefixCylinder a b c anchor).card : ℝ) := by
  have hp : (0 : ℝ) < (freshPrefixCylinder a b c anchor).card :=
    Nat.cast_pos.mpr (freshPrefixCylinder_card_pos a b c anchor)
  have h := (conditionalFreshPacketProbability_eq a b c anchor E).trans_le hE
  exact (div_le_iff₀ hp).mp h

theorem freshPacket_conditional_indicator_count (a b c : ℕ) (anchor : FairBitTape a)
    (E : FairBitTape a → FairBitTape b → Prop) [∀ p, DecidablePred (E p)]
    (q : ℝ) (hE : uniformFiniteProbability (E anchor) ≤ q) :
    (∑ tape : FairBitTape (a + (b + c)),
      if (freshPacketFactor a b c tape).1 = anchor then
        (if E anchor (freshPacketFactor a b c tape).2.1 then (1 : ℝ) else 0) else 0) ≤
      q * ∑ tape : FairBitTape (a + (b + c)),
        if (freshPacketFactor a b c tape).1 = anchor then (1 : ℝ) else 0 := by
  classical
  have heq (tape : FairBitTape (a + (b + c))) :
      (if (freshPacketFactor a b c tape).1 = anchor then
        (if E anchor (freshPacketFactor a b c tape).2.1 then (1 : ℝ) else 0) else 0) =
      (if (freshPacketFactor a b c tape).1 = anchor ∧
        E anchor (freshPacketFactor a b c tape).2.1 then (1 : ℝ) else 0) := by
    by_cases hp : (freshPacketFactor a b c tape).1 = anchor <;> simp [hp]
  simp_rw [heq]
  rw [AdaptiveHistory.indicator_sum_eq_card, AdaptiveHistory.indicator_sum_eq_card]
  have he : finiteEventSet (fun tape : FairBitTape (a + (b + c)) =>
      (freshPacketFactor a b c tape).1 = anchor ∧
        E anchor (freshPacketFactor a b c tape).2.1) = freshEventCylinder a b c anchor E := by
    ext tape
    simp [freshEventCylinder]
  have hp : finiteEventSet (fun tape : FairBitTape (a + (b + c)) =>
      (freshPacketFactor a b c tape).1 = anchor) = freshPrefixCylinder a b c anchor := by
    ext tape
    simp [freshPrefixCylinder]
  rw [he, hp]
  exact freshPacket_conditional_failure_count a b c anchor E q hE

#print axioms freshPacketFactor_prefix
#print axioms freshPacketFactor_packet
#print axioms freshEventCylinder_card
#print axioms freshPrefixCylinder_card
#print axioms freshPrefixCylinder_card_pos
#print axioms conditionalFreshPacketProbability_eq
#print axioms freshPacket_conditional_failure_count
#print axioms freshPacket_conditional_indicator_count
end SchurFormal
