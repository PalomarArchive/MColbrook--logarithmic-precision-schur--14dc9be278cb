module
public import Schur.MachineSafety
public import Schur.ExecutionComposition
public section
namespace SchurFormal.Operational
set_option autoImplicit false

theorem runFrom_precision_eq_some {inputOrder cap : ℕ} (P : Program)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (b : ℕ) (precision : s.precision=some b) (T : ℕ) :
    (runFrom P A tape s T).precision=some b := by
  induction T with
  | zero => exact precision
  | succ T ih => exact transition_precision_eq_of_some P A tape _ b ih

end SchurFormal.Operational
