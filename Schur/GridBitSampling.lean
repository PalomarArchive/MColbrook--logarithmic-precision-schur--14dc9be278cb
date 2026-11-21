module

public import Schur.GridSeparation
public import Init.Data.BitVec.Lemmas
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Exact finite fair-bit refinement of the dyadic grid-offset distribution.
The executable encoder is little endian and uses exactly the supplied bits.
The event-cardinality proofs do not assume a sampling or independence bound. -/

public section

namespace SchurFormal

abbrev FairBitTape (k : ℕ) := Fin k → Bool

@[expose] def wordOfBits {k : ℕ} (t : FairBitTape k) : Fin (2 ^ k) :=
  ((BitVec.ofBoolListLE (List.ofFn t)).cast (by simp)).toFin

@[expose] def bitsOfWord {k : ℕ} (j : Fin (2 ^ k)) : FairBitTape k :=
  fun i => (BitVec.ofFin j).getLsbD i.val

@[simp]
theorem bitsOfWord_wordOfBits {k : ℕ} (t : FairBitTape k) :
    bitsOfWord (wordOfBits t) = t := by
  funext i
  have h : (BitVec.ofBoolListLE (List.ofFn t)).getLsbD i.val = t i := by
    rw [BitVec.getLsbD_ofBoolListLE]
    simp [List.getD_eq_getElem?_getD, i.is_lt]
  simpa only [bitsOfWord, wordOfBits, BitVec.ofFin_toFin, BitVec.getLsbD_cast] using h

@[simp]
theorem wordOfBits_bitsOfWord {k : ℕ} (j : Fin (2 ^ k)) :
    wordOfBits (bitsOfWord j) = j := by
  have hvec : BitVec.ofFin (wordOfBits (bitsOfWord j)) = BitVec.ofFin j := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    exact congrFun (bitsOfWord_wordOfBits (bitsOfWord j)) ⟨i, hi⟩
  simpa using congrArg BitVec.toFin hvec

@[expose] def bitsWordEquiv (k : ℕ) : FairBitTape k ≃ Fin (2 ^ k) where
  toFun := wordOfBits
  invFun := bitsOfWord
  left_inv := bitsOfWord_wordOfBits
  right_inv := wordOfBits_bitsOfWord

/-- Split adjacent tape blocks without changing, dropping or reusing a bit. -/
@[expose] def bitTapeSplit (a b : ℕ) :
    FairBitTape (a + b) ≃ FairBitTape a × FairBitTape b :=
  (Equiv.arrowCongr (finSumFinEquiv.symm : Fin (a + b) ≃ Fin a ⊕ Fin b)
    (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow (Fin a) (Fin b) Bool)

@[simp]
theorem bitTapeSplit_fst (a b : ℕ) (t : FairBitTape (a + b)) (i : Fin a) :
    (bitTapeSplit a b t).1 i = t (Fin.castAdd b i) := by
  rfl

@[simp]
theorem bitTapeSplit_snd (a b : ℕ) (t : FairBitTape (a + b)) (i : Fin b) :
    (bitTapeSplit a b t).2 i = t (Fin.natAdd a i) := by
  rfl

@[expose] def gridPairOfBits (k : ℕ) :
    FairBitTape (k + k) ≃ Fin (2 ^ k) × Fin (2 ^ k) :=
  (bitTapeSplit k k).trans ((bitsWordEquiv k).prodCongr (bitsWordEquiv k))

@[expose] noncomputable def finiteEventSet {α : Type*} [Fintype α]
    (E : α → Prop) : Finset α := by
  classical
  exact Finset.univ.filter E

@[simp]
theorem mem_finiteEventSet {α : Type*} [Fintype α] (E : α → Prop) (a : α) :
    a ∈ finiteEventSet E ↔ E a := by
  classical
  simp [finiteEventSet]

@[expose] noncomputable def uniformFiniteProbability {α : Type*} [Fintype α]
    (E : α → Prop) : ℝ :=
  ((finiteEventSet E).card : ℝ) / (Fintype.card α : ℝ)

theorem uniformFiniteProbability_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (E : β → Prop) :
    uniformFiniteProbability (fun a => E (e a)) = uniformFiniteProbability E := by
  classical
  have hcard : (finiteEventSet (fun a => E (e a))).card =
      (finiteEventSet E).card := by
    apply Finset.card_equiv e
    intro a
    simp
  unfold uniformFiniteProbability
  rw [hcard, Fintype.card_congr e]

theorem uniformFiniteProbability_mem {α : Type*} [Fintype α] (S : Finset α) :
    uniformFiniteProbability (fun a => a ∈ S) =
      (S.card : ℝ) / (Fintype.card α : ℝ) := by
  classical
  unfold uniformFiniteProbability
  apply congrArg (fun T : Finset α => (T.card : ℝ) / (Fintype.card α : ℝ))
  ext a
  simp

/-- Actual fraction of bad seeds in the two k-bit offset words. -/
@[expose] noncomputable def bitGridFailureProbability {n : ℕ}
    (points : Fin n → ℂ) (h η : ℝ) (k : ℕ) : ℝ :=
  uniformFiniteProbability (fun t : FairBitTape (k + k) =>
    gridPairOfBits k t ∈ gridBadOffsets points h η (2 ^ k))

theorem bitGridFailureProbability_eq {n : ℕ} (points : Fin n → ℂ)
    (h η : ℝ) (k : ℕ) :
    bitGridFailureProbability points h η k = gridFailureProbability points h η (2 ^ k) := by
  unfold bitGridFailureProbability
  rw [uniformFiniteProbability_equiv, uniformFiniteProbability_mem]
  rfl

theorem bitGridMargin {n : ℕ} (points : Fin n → ℂ) (h η : ℝ) (k : ℕ)
    (hh : 0 < h) (hη : 0 ≤ η) :
    bitGridFailureProbability points h η k ≤ 4 * n * η / h + 4 * n / (2 ^ k) := by
  rw [bitGridFailureProbability_eq]
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    simultaneousGridMargin points h η (2 ^ k) hh hη (by positivity)


theorem fairBitTape_card (k : ℕ) : Fintype.card (FairBitTape k) = 2 ^ k := by
  simpa using Fintype.card_congr (bitsWordEquiv k)

/-- Factor a tape into an earlier prefix, two fresh grid words and an unused suffix. -/
@[expose] def gridTapeFactor (a k c : ℕ) :
    FairBitTape (a + ((k + k) + c)) ≃
      FairBitTape a × ((Fin (2 ^ k) × Fin (2 ^ k)) × FairBitTape c) :=
  (bitTapeSplit a ((k + k) + c)).trans
    ((Equiv.refl (FairBitTape a)).prodCongr
      ((bitTapeSplit (k + k) c).trans
        ((gridPairOfBits k).prodCongr (Equiv.refl (FairBitTape c)))))

@[simp]
theorem gridTapeFactor_prefix (a k c : ℕ)
    (t : FairBitTape (a + ((k + k) + c))) (i : Fin a) :
    (gridTapeFactor a k c t).1 i = t (Fin.castAdd ((k + k) + c) i) := by
  rfl

@[expose] noncomputable def gridPrefixCylinder (a k c : ℕ) (p : FairBitTape a) :
    Finset (FairBitTape (a + ((k + k) + c))) := by
  classical
  exact Finset.univ.filter (fun t => (gridTapeFactor a k c t).1 = p)

/-- A fresh-grid event may depend arbitrarily on the previously observed prefix. -/
@[expose] noncomputable def gridEventCylinder (a k c : ℕ) (p : FairBitTape a)
    (E : FairBitTape a → (Fin (2 ^ k) × Fin (2 ^ k)) → Prop) :
    Finset (FairBitTape (a + ((k + k) + c))) := by
  classical
  exact Finset.univ.filter (fun t =>
    (gridTapeFactor a k c t).1 = p ∧ E p (gridTapeFactor a k c t).2.1)

theorem gridEventCylinder_card (a k c : ℕ) (p : FairBitTape a)
    (E : FairBitTape a → (Fin (2 ^ k) × Fin (2 ^ k)) → Prop) :
    (gridEventCylinder a k c p E).card =
      (finiteEventSet (E p)).card * Fintype.card (FairBitTape c) := by
  classical
  let T := ({p} : Finset (FairBitTape a)).product
    ((finiteEventSet (E p)).product (Finset.univ : Finset (FairBitTape c)))
  have hcard : (gridEventCylinder a k c p E).card = T.card := by
    unfold gridEventCylinder
    apply Finset.card_equiv (gridTapeFactor a k c)
    intro t
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.product_eq_sprod, Finset.mem_product, Finset.mem_singleton,
      mem_finiteEventSet, and_true]
  rw [hcard]
  simp only [T, Finset.product_eq_sprod, Finset.card_product, Finset.card_singleton,
    Finset.card_univ, one_mul]

theorem gridPrefixCylinder_card (a k c : ℕ) (p : FairBitTape a) :
    (gridPrefixCylinder a k c p).card =
      Fintype.card (Fin (2 ^ k) × Fin (2 ^ k)) * Fintype.card (FairBitTape c) := by
  classical
  have hset : gridPrefixCylinder a k c p =
      gridEventCylinder a k c p (fun _ _ => True) := by
    ext t
    simp [gridPrefixCylinder, gridEventCylinder]
  rw [hset, gridEventCylinder_card]
  simp [finiteEventSet]

theorem gridPrefixCylinder_card_pos (a k c : ℕ) (p : FairBitTape a) :
    0 < (gridPrefixCylinder a k c p).card := by
  rw [gridPrefixCylinder_card]
  have hpair : 0 < Fintype.card (Fin (2 ^ k) × Fin (2 ^ k)) := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    positivity
  have htail : 0 < Fintype.card (FairBitTape c) := by
    rw [fairBitTape_card]
    positivity
  exact Nat.mul_pos hpair htail

/-- This ratio is the actual conditional probability on a positive-cardinality cylinder. -/
@[expose] noncomputable def conditionalFreshGridProbability (a k c : ℕ) (p : FairBitTape a)
    (E : FairBitTape a → (Fin (2 ^ k) × Fin (2 ^ k)) → Prop) : ℝ :=
  ((gridEventCylinder a k c p E).card : ℝ) / ((gridPrefixCylinder a k c p).card : ℝ)

theorem conditionalFreshGridProbability_eq (a k c : ℕ) (p : FairBitTape a)
    (E : FairBitTape a → (Fin (2 ^ k) × Fin (2 ^ k)) → Prop) :
    conditionalFreshGridProbability a k c p E = uniformFiniteProbability (E p) := by
  classical
  have htail : 0 < (Fintype.card (FairBitTape c) : ℝ) := by
    rw [fairBitTape_card]
    positivity
  unfold conditionalFreshGridProbability uniformFiniteProbability
  rw [gridEventCylinder_card, gridPrefixCylinder_card]
  simp only [Nat.cast_mul]
  exact mul_div_mul_right _ _ (ne_of_gt htail)

/-- The points may be any function of the earlier bits. No independence hypothesis is added. -/
theorem conditionalBitGridMargin {a n : ℕ} (points : FairBitTape a → Fin n → ℂ)
    (h η : ℝ) (k c : ℕ) (p : FairBitTape a) (hh : 0 < h) (hη : 0 ≤ η) :
    conditionalFreshGridProbability a k c p
      (fun q j => j ∈ gridBadOffsets (points q) h η (2 ^ k)) ≤
        4 * n * η / h + 4 * n / (2 ^ k) := by
  rw [conditionalFreshGridProbability_eq, uniformFiniteProbability_mem]
  change gridFailureProbability (points p) h η (2 ^ k) ≤ _
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using
    simultaneousGridMargin (points p) h η (2 ^ k) hh hη (by positivity)

end SchurFormal
