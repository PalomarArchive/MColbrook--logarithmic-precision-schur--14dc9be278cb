module

public import Schur.GridBitSampling
public import Schur.TapeLocality

public section

namespace SchurFormal.AdaptiveHistory

set_option autoImplicit false

theorem sum_history_weights {Ω H : Type*} [Fintype Ω] [Fintype H] [DecidableEq H]
    (history : Ω → H) (weight : Ω → ℝ) :
    (∑ h : H, ∑ ω : Ω, if history ω = h then weight ω else 0) = ∑ ω : Ω, weight ω := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω hω
  simp

theorem conditional_failure_count {Ω H : Type*} [Fintype Ω] [Fintype H] [DecidableEq H]
    (history : Ω → H) (bad : Ω → Prop) [DecidablePred bad] (q : ℝ)
    (h : ∀ h : H,
      (∑ ω : Ω, if history ω = h then (if bad ω then (1 : ℝ) else 0) else 0) ≤
        q * (∑ ω : Ω, if history ω = h then (1 : ℝ) else 0)) :
    (∑ ω : Ω, if bad ω then (1 : ℝ) else 0) ≤ q * Fintype.card Ω := by
  classical
  have hsum := Finset.sum_le_sum (fun h' (_ : h' ∈ (Finset.univ : Finset H)) => h h')
  rw [sum_history_weights, ← Finset.mul_sum, sum_history_weights] at hsum
  simpa using hsum

theorem failure_indicator_union {Ω I : Type*} [Fintype I]
    (bad : I → Ω → Prop) [∀ i, DecidablePred (bad i)] (ω : Ω) :
    (if ∃ i, bad i ω then (1 : ℝ) else 0) ≤ ∑ i : I, if bad i ω then (1 : ℝ) else 0 := by
  classical
  by_cases h : ∃ i, bad i ω
  · obtain ⟨i, hi⟩ := h
    have hsum : (if bad i ω then (1 : ℝ) else 0) ≤
        ∑ j : I, if bad j ω then (1 : ℝ) else 0 :=
      Finset.single_le_sum
        (fun j (_ : j ∈ (Finset.univ : Finset I)) =>
          show 0 ≤ (if bad j ω then (1 : ℝ) else 0) by split <;> norm_num)
        (Finset.mem_univ i)
    rw [ite_eq_left hi] at hsum
    rw [ite_eq_left (show ∃ i, bad i ω from ⟨i, hi⟩)]
    exact hsum
  · have hn : ∀ i, ¬ bad i ω := by simpa using h
    simp [hn]

theorem adaptive_union_failure_count {Ω I H : Type*}
    [Fintype Ω] [Fintype I] [Fintype H] [DecidableEq H]
    (history : I → Ω → H) (bad : I → Ω → Prop) [∀ i, DecidablePred (bad i)] (q : I → ℝ)
    (h : ∀ i (h' : H),
      (∑ ω : Ω, if history i ω = h' then (if bad i ω then (1 : ℝ) else 0) else 0) ≤
        q i * (∑ ω : Ω, if history i ω = h' then (1 : ℝ) else 0)) :
    (∑ ω : Ω, if ∃ i, bad i ω then (1 : ℝ) else 0) ≤
      (∑ i : I, q i) * Fintype.card Ω := by
  classical
  calc
    _ ≤ ∑ ω : Ω, ∑ i : I, if bad i ω then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro ω hω
      exact failure_indicator_union bad ω
    _ = ∑ i : I, ∑ ω : Ω, if bad i ω then (1 : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ i : I, q i * Fintype.card Ω := by
      apply Finset.sum_le_sum
      intro i hi
      exact conditional_failure_count (history i) (bad i) (q i) (h i)
    _ = _ := by rw [Finset.sum_mul]

theorem conditional_weight_count {Ω H : Type*} [Fintype Ω] [Fintype H] [DecidableEq H]
    (history : Ω → H) (weight : Ω → ℝ) (q : ℝ)
    (h : ∀ h : H,
      (∑ ω : Ω, if history ω = h then weight ω else 0) ≤
        q * (∑ ω : Ω, if history ω = h then (1 : ℝ) else 0)) :
    (∑ ω : Ω, weight ω) ≤ q * Fintype.card Ω := by
  classical
  have hsum := Finset.sum_le_sum (fun h' (_ : h' ∈ (Finset.univ : Finset H)) => h h')
  rw [sum_history_weights, ← Finset.mul_sum, sum_history_weights] at hsum
  simpa using hsum

@[expose] def observedHistory {cap : ℕ}
    (stop : (Fin cap → Bool) → Fin (cap + 1)) (tape : Fin cap → Bool) :
    Fin (cap + 1) × (Fin cap → Bool) :=
  (stop tape, fun j => if j.val < (stop tape).val then tape j else false)

@[expose] def PrefixStopping {cap : ℕ}
    (stop : (Fin cap → Bool) → Fin (cap + 1)) : Prop :=
  ∀ anchor tape, (∀ j : Fin cap, j.val < (stop anchor).val → tape j = anchor j) →
    stop tape = stop anchor

theorem observedHistory_eq_implies_prefix {cap : ℕ}
    (stop : (Fin cap → Bool) → Fin (cap + 1)) (tape anchor : Fin cap → Bool)
    (h : observedHistory stop tape = observedHistory stop anchor) :
    ∀ j : Fin cap, j.val < (stop anchor).val → tape j = anchor j := by
  have hstop := congrArg Prod.fst h
  change stop tape = stop anchor at hstop
  intro j hj
  have hbits := congrArg (fun v : Fin (cap + 1) × (Fin cap → Bool) => v.2 j) h
  simpa [observedHistory, hstop, hj] using hbits

theorem observedHistory_eq_of_prefix {cap : ℕ}
    (stop : (Fin cap → Bool) → Fin (cap + 1)) (hstopping : PrefixStopping stop)
    (tape anchor : Fin cap → Bool)
    (hprefix : ∀ j : Fin cap, j.val < (stop anchor).val → tape j = anchor j) :
    observedHistory stop tape = observedHistory stop anchor := by
  have hstop := hstopping anchor tape hprefix
  apply Prod.ext
  · exact hstop
  · funext j
    by_cases hj : j.val < (stop anchor).val
    · simp [observedHistory, hstop, hj, hprefix j hj]
    · simp [observedHistory, hstop, hj]

theorem observedHistory_fibre {cap : ℕ}
    (stop : (Fin cap → Bool) → Fin (cap + 1)) (hstopping : PrefixStopping stop)
    (tape anchor : Fin cap → Bool) :
    observedHistory stop tape = observedHistory stop anchor ↔
      ∀ j : Fin cap, j.val < (stop anchor).val → tape j = anchor j :=
  ⟨observedHistory_eq_implies_prefix stop tape anchor,
    observedHistory_eq_of_prefix stop hstopping tape anchor⟩

theorem transition_usedBits_le_cap {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (h : s.usedBits ≤ cap) :
    (transition P A tape s).usedBits ≤ cap := by
  classical
  cases hs : s.status <;> cases hi : P.code s.pc <;> cases hp : s.precision <;>
    simp_all [transition]
  all_goals split <;> simp_all

theorem execution_usedBits_le_cap {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kδ kp : ℕ) (tape : Fin cap → Bool) (steps : ℕ) :
    (execution P A kδ kp tape steps).usedBits ≤ cap := by
  induction steps with
  | zero => simp [execution, initialState]
  | succ steps ih => exact transition_usedBits_le_cap P A tape _ ih

@[expose] noncomputable def executionReadCount {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kδ kp steps : ℕ) (tape : Fin cap → Bool) :
    Fin (cap + 1) :=
  ⟨(execution P A kδ kp tape steps).usedBits,
    Nat.lt_succ_of_le (execution_usedBits_le_cap P A kδ kp tape steps)⟩

theorem executionReadCount_prefixStopping {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kδ kp steps : ℕ) :
    PrefixStopping (executionReadCount P A kδ kp steps (cap := cap)) := by
  intro anchor tape hprefix
  apply Fin.ext
  have heq := execution_tape_prefix P A kδ kp steps
    (execution P A kδ kp anchor steps).usedBits anchor tape
    (fun j hj => (hprefix j hj).symm) le_rfl
  exact (congrArg MachineState.usedBits heq).symm

@[expose] noncomputable def stoppedReadCount {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kδ kp : ℕ)
    (time : (Fin cap → Bool) → ℕ) (tape : Fin cap → Bool) : Fin (cap + 1) :=
  executionReadCount P A kδ kp (time tape) tape

theorem stoppedReadCount_prefixStopping {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kδ kp : ℕ)
    (time : (Fin cap → Bool) → ℕ)
    (hstop : ∀ anchor tape,
      (∀ j, j ≤ time anchor →
        execution P A kδ kp anchor j = execution P A kδ kp tape j) →
      time tape = time anchor) :
    PrefixStopping (stoppedReadCount P A kδ kp time) := by
  intro anchor tape hprefix
  have htrace := execution_prefix_all_le P A kδ kp (time anchor)
    (execution P A kδ kp anchor (time anchor)).usedBits anchor tape
    (fun j hj => (hprefix j hj).symm) le_rfl
  have htime := hstop anchor tape htrace
  apply Fin.ext
  change (execution P A kδ kp tape (time tape)).usedBits =
    (execution P A kδ kp anchor (time anchor)).usedBits
  rw [htime]
  exact (congrArg MachineState.usedBits (htrace (time anchor) le_rfl)).symm

theorem firstHit_time_trace_stopping {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kδ kp limit : ℕ)
    (hit : MachineState P → Prop) (time : (Fin cap → Bool) → ℕ)
    (hbound : ∀ tape, time tape ≤ limit)
    (hat : ∀ tape, time tape < limit → hit (execution P A kδ kp tape (time tape)))
    (hbefore : ∀ tape j, j < time tape → ¬ hit (execution P A kδ kp tape j)) :
    ∀ anchor tape,
      (∀ j, j ≤ time anchor →
        execution P A kδ kp anchor j = execution P A kδ kp tape j) →
      time tape = time anchor := by
  intro anchor tape htrace
  apply Nat.le_antisymm
  · by_contra hle
    have hlt : time anchor < time tape := by omega
    have hvalid : time anchor < limit := lt_of_lt_of_le hlt (hbound tape)
    have hhit := hat anchor hvalid
    rw [htrace (time anchor) le_rfl] at hhit
    exact hbefore tape (time anchor) hlt hhit
  · by_contra hle
    have hlt : time tape < time anchor := by omega
    have hvalid : time tape < limit := lt_of_lt_of_le hlt (hbound anchor)
    have hhit := hat tape hvalid
    rw [← htrace (time tape) hlt.le] at hhit
    exact hbefore anchor (time tape) hlt hhit

@[expose] noncomputable def firstHitTime {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kδ kp limit : ℕ)
    (hit : MachineState P → Prop) (tape : Fin cap → Bool) : ℕ := by
  classical
  exact if h : ∃ j, j < limit ∧ hit (execution P A kδ kp tape j) then Nat.find h else limit

theorem firstHitTime_le_limit {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kδ kp limit : ℕ)
    (hit : MachineState P → Prop) (tape : Fin cap → Bool) :
    firstHitTime P A kδ kp limit hit tape ≤ limit := by
  classical
  unfold firstHitTime
  split_ifs with h
  · exact (Nat.find_spec h).1.le
  · exact le_rfl

theorem firstHitTime_hit {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kδ kp limit : ℕ)
    (hit : MachineState P → Prop) (tape : Fin cap → Bool)
    (hlt : firstHitTime P A kδ kp limit hit tape < limit) :
    hit (execution P A kδ kp tape (firstHitTime P A kδ kp limit hit tape)) := by
  classical
  by_cases h : ∃ j, j < limit ∧ hit (execution P A kδ kp tape j)
  · simpa [firstHitTime, h] using (Nat.find_spec h).2
  · simp [firstHitTime, h] at hlt

theorem firstHitTime_before {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kδ kp limit : ℕ)
    (hit : MachineState P → Prop) (tape : Fin cap → Bool) (j : ℕ)
    (hj : j < firstHitTime P A kδ kp limit hit tape) :
    ¬ hit (execution P A kδ kp tape j) := by
  classical
  intro hhit
  by_cases h : ∃ k, k < limit ∧ hit (execution P A kδ kp tape k)
  · have hj' : j < Nat.find h := by simpa [firstHitTime, h] using hj
    have hjlimit : j < limit := hj'.trans (Nat.find_spec h).1
    exact (not_lt_of_ge (Nat.find_min' h ⟨hjlimit, hhit⟩)) hj'
  · have hjlimit : j < limit := by simpa [firstHitTime, h] using hj
    exact h ⟨j, hjlimit, hhit⟩

theorem firstHitReadCount_prefixStopping {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kδ kp limit : ℕ)
    (hit : MachineState P → Prop) :
    PrefixStopping (stoppedReadCount P A kδ kp
      (firstHitTime P A kδ kp limit hit (cap := cap))) := by
  apply stoppedReadCount_prefixStopping
  exact firstHit_time_trace_stopping P A kδ kp limit hit _
    (firstHitTime_le_limit P A kδ kp limit hit)
    (firstHitTime_hit P A kδ kp limit hit)
    (firstHitTime_before P A kδ kp limit hit)

theorem prefix_conditional_failure_count {cap : ℕ}
    (stop : (Fin cap → Bool) → Fin (cap + 1)) (hstopping : PrefixStopping stop)
    (bad : (Fin cap → Bool) → Prop) [DecidablePred bad] (q : ℝ)
    (h : ∀ anchor : Fin cap → Bool,
      (∑ tape : Fin cap → Bool,
        if ∀ j : Fin cap, j.val < (stop anchor).val → tape j = anchor j then
          (if bad tape then (1 : ℝ) else 0) else 0) ≤
      q * (∑ tape : Fin cap → Bool,
        if ∀ j : Fin cap, j.val < (stop anchor).val → tape j = anchor j then
          (1 : ℝ) else 0)) :
    (∑ tape : Fin cap → Bool, if bad tape then (1 : ℝ) else 0) ≤
      q * Fintype.card (Fin cap → Bool) := by
  classical
  apply conditional_failure_count (observedHistory stop) bad q
  intro history
  by_cases hrep : ∃ anchor, observedHistory stop anchor = history
  · obtain ⟨anchor, rfl⟩ := hrep
    simp_rw [observedHistory_fibre stop hstopping]
    exact h anchor
  · have hne : ∀ tape, observedHistory stop tape ≠ history := by
      intro tape heq
      exact hrep ⟨tape, heq⟩
    simp [hne]

end SchurFormal.AdaptiveHistory
