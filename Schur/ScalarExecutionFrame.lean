module

public import Schur.SubroutineFrame

/-! Metadata preserved by scalar-only instruction sequences. -/

public section
namespace SchurFormal.Operational
set_option autoImplicit false

@[expose] def ScalarOnly {R N L K : ℕ} (i : Instruction R N L K) : Prop :=
  match i with
  | .randomBit _ _ | .store _ _ _ | .selectPrecision _ _ => False
  | _ => True

instance scalarOnly_decidable {R N L K : ℕ} (i : Instruction R N L K) :
    Decidable (ScalarOnly i) := by cases i <;> simp [ScalarOnly] <;> infer_instance

theorem transition_scalar_metadata {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (h : ScalarOnly (P.code s.pc)) :
    (transition P A tape s).memory = s.memory ∧
      (transition P A tape s).precision = s.precision ∧
      (transition P A tape s).usedBits = s.usedBits := by
  cases hs : s.status <;> cases hc : P.code s.pc <;> cases hp : s.precision <;>
    simp_all [transition, ScalarOnly]
  all_goals split <;> simp_all

theorem runFrom_scalar_metadata {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (steps : ℕ)
    (h : ∀ k < steps, ScalarOnly (P.code (runFrom P A tape s k).pc)) :
    (runFrom P A tape s steps).memory = s.memory ∧
      (runFrom P A tape s steps).precision = s.precision ∧
      (runFrom P A tape s steps).usedBits = s.usedBits := by
  induction steps with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    have hf := transition_scalar_metadata A tape (runFrom P A tape s k)
      (h k (by omega))
    have hi := ih (fun j hj => h j (by omega))
    exact ⟨hf.1.trans hi.1, hf.2.1.trans hi.2.1, hf.2.2.trans hi.2.2⟩

end SchurFormal.Operational
