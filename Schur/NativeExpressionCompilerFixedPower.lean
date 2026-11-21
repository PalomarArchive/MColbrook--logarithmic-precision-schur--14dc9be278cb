module
public import Schur.NativeExpressionCompilerBinaryExecution

public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false

@[expose] def Evaluator.revalue {v w : (Fin 3 → ℕ) → ℕ}
    {safe : (Fin 3 → ℕ) → Prop} {bound : (Fin 3 → ℕ) → ℕ}
    (e : Evaluator v safe bound) (h : ∀ args, v args = w args) :
    Evaluator w safe bound where
  program := e.program
  output := e.output
  outputIndex := e.outputIndex
  returnPC := e.returnPC
  returnCode := e.returnCode
  scalar := e.scalar
  correct := by
    intro args hsafe n cap A tape s hpc hs hargs
    obtain ⟨steps, hsteps, hres⟩ := e.correct args hsafe A tape s hpc hs hargs
    exact ⟨steps, hsteps, hres.pc, hres.status, hres.value.trans (h args), hres.frame⟩

@[expose] def fixedPowerEvaluator (k : ℕ) :
    Evaluator (fun args => args 0 ^ k) (fun _ => True) (fun _ => 5 * k + 1) :=
  match k with
  | 0 => literalEvaluator 1
  | k + 1 =>
    let prod := binaryEvaluator (inputEvaluator 0) (fixedPowerEvaluator k) .mul
      (by decide) (by decide)
    let changed := prod.revalue (w := fun args => args 0 ^ (k+1)) (by
      intro args
      simp [naturalOperation, Nat.pow_succ, Nat.mul_comm])
    changed.weaken (fun _ => True) (fun _ => 5 * (k+1) + 1)
      (by intro args h; exact ⟨trivial, trivial⟩)
      (by intro args h; omega)

#print axioms Evaluator.revalue
#print axioms fixedPowerEvaluator
end SchurFormal.NativeControl.Compiler
