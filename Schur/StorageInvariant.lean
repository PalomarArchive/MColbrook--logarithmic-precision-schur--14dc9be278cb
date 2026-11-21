module

public import Schur.Rounding
public import Schur.MachineSafety
public import Mathlib.Logic.Function.Basic
public import Mathlib.Tactic.SplitIfs

/-! Actual storage precision for every finite-machine program and execution.
This does not assert termination, a precision cap or any numerical output. -/

public section

namespace SchurFormal

@[expose] def StorageInvariant {P : Program} (s : MachineState P) : Prop :=
  match s.precision with
  | none => (∀ i, s.reals i = floatZero) ∧ ∀ a, s.memory a = floatZero
  | some b => 2 ≤ b ∧ (∀ i, fitsPrecision b (s.reals i)) ∧
      ∀ a, fitsPrecision b (s.memory a)

theorem initialStorageInvariant (P : Program) (n kδ kp : ℕ) :
    StorageInvariant (initialState P n kδ kp) := by
  simp [StorageInvariant, initialState]

theorem transitionStorageInvariant {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (hinv : StorageInvariant s) :
    StorageInvariant (transition P A tape s) := by
  classical
  have hzero (b : ℕ) : fitsPrecision b floatZero := by
    simp [fitsPrecision, floatZero]
  cases hs : s.status with
  | fault =>
    rw [transition_eq_of_fault P A tape s hs]
    exact hinv
  | halted base =>
    rw [transition_eq_of_halted P A tape s base hs]
    exact hinv
  | running =>
    cases hp : s.precision with
    | none =>
      simp only [StorageInvariant, hp] at hinv
      rcases hinv with ⟨hr, hm⟩
      cases hc : P.code s.pc <;>
        simp only [transition, hs, hc, hp, StorageInvariant] <;>
        (try (repeat' split)) <;>
        try simp_all [StorageInvariant, Function.forall_update_iff, Function.update_apply]
      all_goals
        try intro i
        split_ifs at * <;> simp_all <;> omega
    | some b =>
      simp only [StorageInvariant, hp] at hinv
      rcases hinv with ⟨hb, hr, hm⟩
      have hround (x : ℝ) : fitsPrecision b (roundBits b x) :=
        (roundBits_correct b hb x).1
      cases hc : P.code s.pc <;>
        simp only [transition, hs, hc, hp, StorageInvariant] <;>
        (try (repeat' split)) <;>
        try simp_all [StorageInvariant, Function.forall_update_iff, Function.update_apply]
      all_goals
        try intro i
        split_ifs at * <;> simp_all <;> omega

theorem executionStorageInvariant {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kδ kp : ℕ) (tape : Fin cap → Bool)
    (steps : ℕ) : StorageInvariant (execution P A kδ kp tape steps) := by
  induction steps with
  | zero => exact initialStorageInvariant P n kδ kp
  | succ steps ih => exact transitionStorageInvariant P A tape _ ih

theorem executionStorageFits {n cap : ℕ} (P : Program)
    (A : Matrix (Fin n) (Fin n) ℂ) (kδ kp : ℕ) (tape : Fin cap → Bool)
    (steps b : ℕ) (hp : (execution P A kδ kp tape steps).precision = some b) :
    2 ≤ b ∧
      (∀ i, fitsPrecision b ((execution P A kδ kp tape steps).reals i)) ∧
      ∀ a, fitsPrecision b ((execution P A kδ kp tape steps).memory a) := by
  have hinv := executionStorageInvariant P A kδ kp tape steps
  simpa only [StorageInvariant, hp] using hinv

end SchurFormal
