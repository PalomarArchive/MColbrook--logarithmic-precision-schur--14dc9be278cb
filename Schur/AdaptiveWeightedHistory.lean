module
public import Schur.AdaptiveHistory

/-! Varying draw costs are charged on each realised history before averaging.
The bound uses only the deterministic total cost on each tape. -/

public section
namespace SchurFormal.AdaptiveHistory
set_option autoImplicit false

theorem indicator_sum_eq_card {Ω : Type*} [Fintype Ω]
    (bad : Ω → Prop) [DecidablePred bad] :
    (∑ ω : Ω, if bad ω then (1 : ℝ) else 0) = ((finiteEventSet bad).card : ℝ) := by
  classical
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  apply congrArg (fun S : Finset Ω => (S.card : ℝ))
  ext ω
  simp [finiteEventSet]

theorem conditional_cost_failure_count {Ω H : Type*}
    [Fintype Ω] [Fintype H] [DecidableEq H]
    (history : Ω → H) (bad : Ω → Prop) [DecidablePred bad]
    (cost : H → ℝ) (c : ℝ)
    (h : ∀ hist : H,
      (∑ ω : Ω, if history ω = hist then (if bad ω then (1 : ℝ) else 0) else 0) ≤
        (c * cost hist) * (∑ ω : Ω, if history ω = hist then (1 : ℝ) else 0)) :
    (∑ ω : Ω, if bad ω then (1 : ℝ) else 0) ≤
      c * ∑ ω : Ω, cost (history ω) := by
  classical
  calc
    _ = ∑ hist : H, ∑ ω : Ω,
        if history ω = hist then (if bad ω then (1 : ℝ) else 0) else 0 :=
      (sum_history_weights history (fun ω => if bad ω then (1 : ℝ) else 0)).symm
    _ ≤ ∑ hist : H, (c * cost hist) *
        (∑ ω : Ω, if history ω = hist then (1 : ℝ) else 0) :=
      Finset.sum_le_sum (fun hist _ => h hist)
    _ = c * ∑ hist : H, ∑ ω : Ω,
        if history ω = hist then cost (history ω) else 0 := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro hist _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases heq : history ω = hist <;> simp [heq]
    _ = _ := by rw [sum_history_weights]

theorem adaptive_cost_union_failure_count {Ω I H : Type*}
    [Fintype Ω] [Fintype I] [Fintype H] [DecidableEq H]
    (history : I → Ω → H) (bad : I → Ω → Prop) [∀ i, DecidablePred (bad i)]
    (cost : I → H → ℝ) (c cap : ℝ) (hc : 0 ≤ c)
    (hcost : ∀ ω, (∑ i : I, cost i (history i ω)) ≤ cap)
    (h : ∀ i (hist : H),
      (∑ ω : Ω, if history i ω = hist then (if bad i ω then (1 : ℝ) else 0) else 0) ≤
        (c * cost i hist) * (∑ ω : Ω, if history i ω = hist then (1 : ℝ) else 0)) :
    (∑ ω : Ω, if ∃ i, bad i ω then (1 : ℝ) else 0) ≤
      (c * cap) * (Fintype.card Ω : ℝ) := by
  classical
  calc
    _ ≤ ∑ ω : Ω, ∑ i : I, if bad i ω then (1 : ℝ) else 0 :=
      Finset.sum_le_sum (fun ω _ => failure_indicator_union bad ω)
    _ = ∑ i : I, ∑ ω : Ω, if bad i ω then (1 : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ i : I, c * ∑ ω : Ω, cost i (history i ω) :=
      Finset.sum_le_sum (fun i _ => conditional_cost_failure_count
        (history i) (bad i) (cost i) c (h i))
    _ = c * ∑ ω : Ω, ∑ i : I, cost i (history i ω) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ c * ∑ _ω : Ω, cap := by
      apply mul_le_mul_of_nonneg_left _ hc
      exact Finset.sum_le_sum (fun ω _ => hcost ω)
    _ = _ := by simp; ring

theorem adaptive_cost_union_failure_probability {Ω I H : Type*}
    [Fintype Ω] [Nonempty Ω] [Fintype I] [Fintype H] [DecidableEq H]
    (history : I → Ω → H) (bad : I → Ω → Prop) [∀ i, DecidablePred (bad i)]
    (cost : I → H → ℝ) (c cap : ℝ) (hc : 0 ≤ c)
    (hcost : ∀ ω, (∑ i : I, cost i (history i ω)) ≤ cap)
    (h : ∀ i (hist : H),
      (∑ ω : Ω, if history i ω = hist then (if bad i ω then (1 : ℝ) else 0) else 0) ≤
        (c * cost i hist) * (∑ ω : Ω, if history i ω = hist then (1 : ℝ) else 0)) :
    uniformFiniteProbability (fun ω => ∃ i, bad i ω) ≤ c * cap := by
  classical
  have hcount := adaptive_cost_union_failure_count history bad cost c cap hc hcost h
  have hden : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  unfold uniformFiniteProbability
  rw [← indicator_sum_eq_card]
  exact (div_le_iff₀ hden).mpr hcount

theorem prefix_cost_conditional_counts {cap : ℕ}
    (stop : FairBitTape cap → Fin (cap + 1)) (hstopping : PrefixStopping stop)
    (bad : FairBitTape cap → Prop) [DecidablePred bad]
    (cost : (Fin (cap + 1) × FairBitTape cap) → ℝ) (c : ℝ)
    (h : ∀ anchor : FairBitTape cap,
      (∑ tape : FairBitTape cap,
        if ∀ j : Fin cap, j.val < (stop anchor).val → tape j = anchor j then
          (if bad tape then (1 : ℝ) else 0) else 0) ≤
      (c * cost (observedHistory stop anchor)) *
        (∑ tape : FairBitTape cap,
          if ∀ j : Fin cap, j.val < (stop anchor).val → tape j = anchor j then
            (1 : ℝ) else 0)) :
    ∀ hist : Fin (cap + 1) × FairBitTape cap,
      (∑ tape : FairBitTape cap,
        if observedHistory stop tape = hist then (if bad tape then (1 : ℝ) else 0) else 0) ≤
      (c * cost hist) * (∑ tape : FairBitTape cap,
        if observedHistory stop tape = hist then (1 : ℝ) else 0) := by
  classical
  intro hist
  by_cases hrep : ∃ anchor, observedHistory stop anchor = hist
  · obtain ⟨anchor, rfl⟩ := hrep
    simp_rw [observedHistory_fibre stop hstopping]
    exact h anchor
  · have hne : ∀ tape, observedHistory stop tape ≠ hist := by
      intro tape heq
      exact hrep ⟨tape, heq⟩
    simp [hne]

theorem adaptive_prefix_cost_union_failure_probability {cap : ℕ} {I : Type*} [Fintype I]
    (stop : I → FairBitTape cap → Fin (cap + 1))
    (hstopping : ∀ i, PrefixStopping (stop i))
    (bad : I → FairBitTape cap → Prop) [∀ i, DecidablePred (bad i)]
    (cost : I → (Fin (cap + 1) × FairBitTape cap) → ℝ)
    (c totalCap : ℝ) (hc : 0 ≤ c)
    (hcost : ∀ tape, (∑ i : I, cost i (observedHistory (stop i) tape)) ≤ totalCap)
    (h : ∀ i (anchor : FairBitTape cap),
      (∑ tape : FairBitTape cap,
        if ∀ j : Fin cap, j.val < (stop i anchor).val → tape j = anchor j then
          (if bad i tape then (1 : ℝ) else 0) else 0) ≤
      (c * cost i (observedHistory (stop i) anchor)) *
        (∑ tape : FairBitTape cap,
          if ∀ j : Fin cap, j.val < (stop i anchor).val → tape j = anchor j then
            (1 : ℝ) else 0)) :
    uniformFiniteProbability (fun tape => ∃ i, bad i tape) ≤ c * totalCap := by
  classical
  apply adaptive_cost_union_failure_probability
    (fun i => observedHistory (stop i)) bad cost c totalCap hc hcost
  intro i
  exact prefix_cost_conditional_counts (stop i) (hstopping i) (bad i) (cost i) c (h i)

#print axioms indicator_sum_eq_card
#print axioms conditional_cost_failure_count
#print axioms adaptive_cost_union_failure_count
#print axioms adaptive_cost_union_failure_probability
#print axioms prefix_cost_conditional_counts
#print axioms adaptive_prefix_cost_union_failure_probability
end SchurFormal.AdaptiveHistory
