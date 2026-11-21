module

public import Schur.Model

/-!
# Unconditional mechanics of the finite machine

These invariants hold for every program and input in `Schur.Model`.
They do not assert that a Schur program exists, halts, meets the prescribed
precision or cost cap, or returns a correct decomposition.
-/

public section

namespace SchurFormal

theorem instructionCost_le_one {P : Program} (s : MachineState P) :
    instructionCost s ≤ 1 := by
  cases hs : s.status <;> simp [instructionCost, hs]

/-- A finite execution cannot charge more than one unit per elapsed step. -/
theorem executionCost_le_steps {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kδ kp : ℕ) (tape : Fin cap → Bool)
    (steps : ℕ) : executionCost P A kδ kp tape steps ≤ steps := by
  unfold executionCost
  calc
    _ ≤ ∑ t ∈ Finset.range steps, (1 : ℕ) := by
      apply Finset.sum_le_sum
      intro t ht
      exact instructionCost_le_one _
    _ = steps := by simp

theorem transition_eq_of_fault {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (hs : s.status = .fault) :
    transition P A tape s = s := by
  simp [transition, hs]

theorem transition_eq_of_halted {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (base : ℕ) (hs : s.status = .halted base) :
    transition P A tape s = s := by
  simp [transition, hs]

/-- A stopped state remains unchanged for all subsequent elapsed steps. -/
theorem execution_eq_after_stop {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kδ kp : ℕ) (tape : Fin cap → Bool)
    (steps extra : ℕ)
    (hs : (execution P A kδ kp tape steps).status ≠ .running) :
    execution P A kδ kp tape (steps + extra) = execution P A kδ kp tape steps := by
  have hfixed : transition P A tape (execution P A kδ kp tape steps) =
      execution P A kδ kp tape steps := by
    cases hstatus : (execution P A kδ kp tape steps).status with
    | running => exact False.elim (hs hstatus)
    | fault => exact transition_eq_of_fault P A tape _ hstatus
    | halted base => exact transition_eq_of_halted P A tape _ base hstatus
  induction extra with
  | zero => simp
  | succ extra ih =>
    rw [Nat.add_succ, execution, ih]
    exact hfixed

/-- Only a random-bit instruction increments this counter, and then by one. -/
theorem transition_usedBits_le {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) : (transition P A tape s).usedBits ≤ s.usedBits + 1 := by
  classical
  cases hs : s.status with
  | fault => simp [transition, hs]
  | halted base => simp [transition, hs]
  | running =>
    cases hc : P.code s.pc <;>
      simp only [transition, hs, hc] <;>
      (repeat' split <;> simp_all)
    all_goals omega

/-- The initial counter is zero, so elapsed steps bound all bit consumption. -/
theorem execution_usedBits_le_steps {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kδ kp : ℕ) (tape : Fin cap → Bool)
    (steps : ℕ) : (execution P A kδ kp tape steps).usedBits ≤ steps := by
  induction steps with
  | zero => simp [execution, initialState]
  | succ steps ih =>
    calc
      (execution P A kδ kp tape (steps + 1)).usedBits ≤
          (execution P A kδ kp tape steps).usedBits + 1 :=
        transition_usedBits_le P A tape _
      _ ≤ steps + 1 := Nat.add_le_add_right ih 1

/-- Selecting a precision is irreversible, even when a later instruction faults. -/
theorem transition_precision_eq_of_some {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (bits : ℕ) (hp : s.precision = some bits) :
    (transition P A tape s).precision = some bits := by
  classical
  cases hs : s.status with
  | fault => simp [transition, hs, hp]
  | halted base => simp [transition, hs, hp]
  | running =>
    cases hc : P.code s.pc <;>
      simp only [transition, hs, hc, hp] <;>
      (repeat' split <;> simp_all)

/-- Once selected, the same precision is retained at every later step. -/
theorem execution_precision_eq_after_selection {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kδ kp : ℕ) (tape : Fin cap → Bool)
    (steps extra bits : ℕ)
    (hp : (execution P A kδ kp tape steps).precision = some bits) :
    (execution P A kδ kp tape (steps + extra)).precision = some bits := by
  induction extra with
  | zero => simpa using hp
  | succ extra ih =>
    rw [Nat.add_succ, execution]
    exact transition_precision_eq_of_some P A tape _ bits ih

end SchurFormal
