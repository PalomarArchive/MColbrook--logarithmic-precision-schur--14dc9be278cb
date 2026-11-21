module
public import Schur.NativeExpressionCompilerCall

public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem evaluator_private_subroutine_call
    {value : (Fin 3 → ℕ) → ℕ} {safe : (Fin 3 → ℕ) → Prop}
    {bound : (Fin 3 → ℕ) → ℕ}
    (ev : Evaluator value safe bound) {Q : Program}
    (e : SubroutineEmbedding ev.program Q)
    (hactive : ∀ pc, pc ≠ ev.returnPC → e.active pc)
    (hout : ∀ i : Fin 3, ∀ j, e.naturals j ≠ inputRegister Q i)
    (args : Fin 3 → ℕ) (hsafe : safe args)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (hpc : s.pc = e.labels 0) (hs : s.status = .running)
    (hargs : ∀ i : Fin 3, s.naturals (e.naturals (inputRegister ev.program i)) = args i) :
    ∃ steps : ℕ, steps ≤ bound args ∧
      EvaluationResult (e.naturals ev.output) (e.labels ev.returnPC)
        s (runFrom Q A tape s steps) (value args) ∧
      ∀ r, (∀ i, e.naturals i ≠ r) →
        (runFrom Q A tape s steps).naturals r = s.naturals r := by
  let u := projectState e.toRegisterEmbedding 0 s
  have huArgs : ∀ i : Fin 3, u.naturals (inputRegister ev.program i) = args i := hargs
  obtain ⟨steps, hsteps, heval⟩ := ev.correct args hsafe A tape u rfl hs huArgs
  have hcall := scalar_subroutine_call e ev.returnPC ev.output ev.returnCode
    hactive ev.scalar A tape s steps hpc ⟨heval.pc, heval.status⟩
  dsimp only at hcall
  rcases hcall with ⟨hpcDst, hsDst, hmem, hprec, hbits, hreals, hnats, hRframe, hNframe⟩
  refine ⟨steps, hsteps, ⟨hpcDst, hsDst, (hnats ev.output).trans heval.value, ?_⟩, hNframe⟩
  constructor
  · funext r
    by_cases hr : ∃ i, e.reals i = r
    · obtain ⟨i, rfl⟩ := hr
      exact (hreals i).trans (congrFun heval.frame.reals i)
    · exact hRframe r (fun i hi => hr ⟨i, hi⟩)
  · exact hmem
  · exact hprec
  · exact hbits
  · intro i
    exact hNframe (inputRegister Q i) (hout i)

#print axioms evaluator_private_subroutine_call
end SchurFormal.NativeControl.Compiler
