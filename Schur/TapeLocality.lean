module

public import Schur.Model

/-! Operational causality for finite fair-bit tapes. These results justify
using only the consumed prefix as the history, including stopping histories.
No distributional independence is an assumption of these machine lemmas. -/

public section

namespace SchurFormal

theorem transition_usedBits_ge {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool) (s : MachineState P) :
    s.usedBits ≤ (transition P A tape s).usedBits := by
  classical
  cases hs : s.status with
  | fault => simp [transition, hs]
  | halted base => simp [transition, hs]
  | running =>
    cases hc : P.code s.pc <;>
      simp only [transition, hs, hc] <;>
      (repeat' split <;> simp_all)
    all_goals omega

theorem transition_tape_prefix {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape₁ tape₂ : Fin cap → Bool)
    (s : MachineState P) (k : ℕ)
    (hagree : ∀ i : Fin cap, i.val < k → tape₁ i = tape₂ i)
    (hnext : (transition P A tape₁ s).usedBits ≤ k) :
    transition P A tape₁ s = transition P A tape₂ s := by
  classical
  cases hs : s.status with
  | fault => simp [transition, hs]
  | halted base => simp [transition, hs]
  | running =>
    cases hc : P.code s.pc <;> simp only [transition, hs, hc]
    by_cases hcap : s.usedBits < cap
    · have hused : s.usedBits < k := by
        have h := hnext
        simp only [transition, hs, hc, dite_eq_left hcap] at h
        omega
      have hbit := hagree ⟨s.usedBits, hcap⟩ hused
      simp [hcap, hbit]
    · simp [hcap]

theorem execution_usedBits_monotone {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kδ kp : ℕ) (tape : Fin cap → Bool) :
    Monotone (fun steps => (execution P A kδ kp tape steps).usedBits) := by
  apply monotone_nat_of_le_succ
  intro steps
  exact transition_usedBits_ge P A tape _

theorem execution_tape_prefix {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kδ kp steps k : ℕ)
    (tape₁ tape₂ : Fin cap → Bool)
    (hagree : ∀ i : Fin cap, i.val < k → tape₁ i = tape₂ i)
    (hused : (execution P A kδ kp tape₁ steps).usedBits ≤ k) :
    execution P A kδ kp tape₁ steps = execution P A kδ kp tape₂ steps := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    have hprev : (execution P A kδ kp tape₁ steps).usedBits ≤ k :=
      (transition_usedBits_ge P A tape₁ _).trans hused
    have heq := ih hprev
    rw [execution, execution, ← heq]
    exact transition_tape_prefix P A tape₁ tape₂ _ k hagree hused

theorem execution_prefix_all_le {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kδ kp steps k : ℕ)
    (tape₁ tape₂ : Fin cap → Bool)
    (hagree : ∀ i : Fin cap, i.val < k → tape₁ i = tape₂ i)
    (hused : (execution P A kδ kp tape₁ steps).usedBits ≤ k) :
    ∀ earlier, earlier ≤ steps →
      execution P A kδ kp tape₁ earlier = execution P A kδ kp tape₂ earlier := by
  intro earlier hearlier
  exact execution_tape_prefix P A kδ kp earlier k tape₁ tape₂ hagree
    (((execution_usedBits_monotone P A kδ kp tape₁) hearlier).trans hused)

end SchurFormal
