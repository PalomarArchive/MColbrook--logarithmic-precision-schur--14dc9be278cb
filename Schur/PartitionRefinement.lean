module
public import Schur.TraceRank
public import Mathlib.Tactic
public section
namespace SchurFormal.PartitionRefinement
set_option backward.isDefEq.respectTransparency false

@[expose] def Positive (L : List ℕ) : Prop := ∀ m ∈ L, 0 < m

theorem length_le_sum (L : List ℕ) (hL : Positive L) : L.length ≤ L.sum := by
  induction L with
  | nil => simp
  | cons m L ih =>
    have hm := hL m (by simp)
    have ht : Positive L := fun k hk => hL k (by simp [hk])
    simp only [List.length_cons,List.sum_cons]
    have hi := ih ht
    omega

theorem member_le_sum (L : List ℕ) (m : ℕ) (hm : m ∈ L) : m ≤ L.sum := by
  induction L with
  | nil => simp at hm
  | cons k L ih =>
    simp only [List.mem_cons] at hm
    simp only [List.sum_cons]
    rcases hm with rfl|hm
    · omega
    · have ht := ih hm
      omega

theorem all_scalar_iff_length (L : List ℕ) (n : ℕ) (hL : Positive L) (hsum : L.sum=n) :
    (∀ m ∈ L, m=1) ↔ L.length=n := by
  suffices (∀ m ∈ L, m=1) ↔ L.length=L.sum by simpa only [hsum] using this
  clear hsum n
  induction L with
  | nil => simp
  | cons m L ih =>
    have hm := hL m (by simp)
    have ht : Positive L := fun k hk => hL k (by simp [hk])
    have htail := length_le_sum L ht
    constructor
    · intro hall
      have hm1 := hall m (by simp)
      have ht1 : ∀ k ∈ L, k=1 := fun k hk => hall k (by simp [hk])
      have hi := (ih ht).mp ht1
      simp only [List.length_cons,List.sum_cons,hm1]
      omega
    · intro heq
      simp only [List.length_cons,List.sum_cons] at heq
      have hm1 : m=1 := by omega
      have hl : L.length=L.sum := by omega
      have hall := (ih ht).mpr hl
      intro k hk
      simp only [List.mem_cons] at hk
      rcases hk with rfl|hk
      · exact hm1
      · exact hall k hk

/-- A rank is reserved before its range request. The step is also the
ghost accounting step when that request subsequently returns exceptionally. -/
inductive Step : List ℕ → List ℕ → ℕ → Prop
  | split (pre post : List ℕ) (m r : ℕ) (hr : 0 < r) (hrm : r < m) :
      Step (pre++m::post) (pre++r::(m-r)::post) (m*r)

theorem step_sum {L M : List ℕ} {cost : ℕ} (h : Step L M cost) : M.sum=L.sum := by
  cases h with
  | split pre post m r hr hrm => simp only [List.sum_append,List.sum_cons]; omega

theorem step_length {L M : List ℕ} {cost : ℕ} (h : Step L M cost) : M.length=L.length+1 := by
  cases h with
  | split pre post m r hr hrm => simp; omega

theorem step_positive {L M : List ℕ} {cost : ℕ} (h : Step L M cost)
    (hL : Positive L) : Positive M := by
  cases h with
  | split pre post m r hr hrm =>
    intro k hk
    simp only [List.mem_append,List.mem_cons] at hk
    rcases hk with hk|rfl|rfl|hk
    · exact hL k (by simp [hk])
    · exact hr
    · omega
    · exact hL k (by simp [hk])

theorem step_cost {L M : List ℕ} {cost n : ℕ} (h : Step L M cost) (hsum : L.sum=n) :
    cost ≤ n^2 := by
  cases h with
  | split pre post m r hr hrm =>
    have hm : m ∈ pre++m::post := by simp
    have hmn := member_le_sum _ m hm
    rw [hsum] at hmn
    nlinarith

inductive Run : List ℕ → ℕ → List ℕ → ℕ → Prop
  | start (L : List ℕ) : Run L 0 L 0
  | next {L M N : List ℕ} {attempts cost stepCost : ℕ}
      (h : Run L attempts M cost) (hs : Step M N stepCost) :
      Run L (attempts+1) N (cost+stepCost)

theorem run_invariants {L M : List ℕ} {attempts cost n : ℕ}
    (h : Run L attempts M cost) (hL : Positive L) (hsum : L.sum=n) :
    Positive M ∧ M.sum=n ∧ M.length=L.length+attempts ∧ cost≤attempts*n^2 := by
  induction h with
  | start => exact ⟨hL,hsum,by simp,by simp⟩
  | @next M N attempts cost stepCost h hs ih =>
    obtain ⟨hM,hMs,hMl,hcost⟩ := ih
    have hNs : N.sum=n := (step_sum hs).trans hMs
    have hNl := step_length hs
    have hstep := step_cost hs hMs
    refine ⟨step_positive hs hM,hNs,by omega,?_⟩
    nlinarith

theorem run_attempt_bound {M : List ℕ} {attempts cost n : ℕ}
    (hn : 0 < n) (h : Run [n] attempts M cost) : attempts≤n-1 := by
  have hpos : Positive [n] := by
    intro m hm
    simp only [List.mem_singleton] at hm
    simpa only [hm] using hn
  obtain ⟨hM,hsum,hlength,hcost⟩ := run_invariants (n:=n) h hpos (by simp)
  have ht := length_le_sum M hM
  simp only [List.length_singleton] at hlength
  omega

theorem run_entry_budget {M : List ℕ} {attempts cost n : ℕ}
    (hn : 0 < n) (h : Run [n] attempts M cost) : n^2+cost≤n^3 := by
  have hpos : Positive [n] := by
    intro m hm
    simp only [List.mem_singleton] at hm
    simpa only [hm] using hn
  obtain ⟨hM,hsum,hlength,hcost⟩ := run_invariants (n:=n) h hpos (by simp)
  have hattempt := run_attempt_bound hn h
  have hmul := Nat.mul_le_mul_right (n^2) hattempt
  have hpred : n-1+1=n := by omega
  nlinarith
end SchurFormal.PartitionRefinement
