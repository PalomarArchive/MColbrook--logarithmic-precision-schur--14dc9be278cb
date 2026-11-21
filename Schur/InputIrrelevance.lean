module
public import Schur.ExecutionComposition
public section
namespace SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def inputFreeInstruction {R N L K : ℕ} :
    Instruction R N L K → Prop
  | .matrixInput _ _ _ => False
  | _ => True

@[expose] def InputFree (P : Program) : Prop :=
  ∀ label, inputFreeInstruction (P.code label)

theorem transition_input_irrelevant {P : Program} {n m cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ)
    (tape : Fin cap → Bool) (s : MachineState P)
    (hfree : inputFreeInstruction (P.code s.pc)) :
    transition P A tape s = transition P B tape s := by
  classical
  cases hs : s.status with
  | fault => simp only [transition,hs]
  | halted base => simp only [transition,hs]
  | running =>
    cases hc : P.code s.pc <;> simp only [hc,inputFreeInstruction] at hfree
    all_goals simp only [transition,hs,hc]

theorem runFrom_input_irrelevant {P : Program} {n m cap : ℕ}
    (hfree : InputFree P)
    (A : Matrix (Fin n) (Fin n) ℂ) (B : Matrix (Fin m) (Fin m) ℂ)
    (tape : Fin cap → Bool) (s : MachineState P) (steps : ℕ) :
    runFrom P A tape s steps = runFrom P B tape s steps := by
  induction steps with
  | zero => rfl
  | succ steps ih =>
    change transition P A tape (runFrom P A tape s steps) =
      transition P B tape (runFrom P B tape s steps)
    rw [ih]
    exact transition_input_irrelevant A B tape _ (hfree _)

end SchurFormal.Operational
