module
public import Schur.NativeBudgetGrowth
public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
open ControlGrowth
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
variable {value : (Fin 3 → ℕ) → ℕ} {safe : (Fin 3 → ℕ) → Prop} {cost : (Fin 3 → ℕ) → ℕ}

theorem EvaluatorBudget.value_le_growth {ev : Evaluator value safe cost}
    (cert : EvaluatorBudget ev) (args : Fin 3 → ℕ) (hSafe : safe args)
    (M : ℕ) (hargs : ∀i,args i ≤ M) : value args ≤ cert.growth args M := by
  let s:=initialState ev.program (args 0) (args 1) (args 2)
  let A : Matrix (Fin 0) (Fin 0) ℂ:=0
  let tape : Fin 0 → Bool:=Fin.elim0
  have hInitArgs : ∀i,s.naturals (inputRegister ev.program i)=args i := by
    intro i
    fin_cases i <;> simp [s,initialState,inputRegister]
  have hInitBound : ∀r,s.naturals r ≤ M := by
    intro r
    dsimp only [s,initialState]
    split_ifs <;> first | exact hargs 0 | exact hargs 1 | exact hargs 2 | omega
  obtain ⟨steps,hsteps,hres⟩:=ev.correct args hSafe A tape s rfl rfl hInitArgs
  have hc:=cert.cap args hSafe A tape s rfl rfl hInitArgs M hInitBound steps ev.output
  rw [hres.value] at hc
  exact hc

theorem EvaluatorBudget.value_exponential {ev : Evaluator value safe cost}
    (cert : EvaluatorBudget ev)
    (args : ℕ → ℕ → ℕ → Fin 3 → ℕ) (M : ℕ → ℕ → ℕ → ℕ)
    (hSafe : ∀n kd kp,Valid n kd kp → safe (args n kd kp))
    (hargs : ∀n kd kp,Valid n kd kp → ∀i,args n kd kp i ≤ M n kd kp)
    (hGrowth : NatExponentialBound (fun n kd kp=>cert.growth (args n kd kp) (M n kd kp))) :
    NatExponentialBound (fun n kd kp=>value (args n kd kp)) := by
  apply exponential_domination hGrowth
  intro n kd kp hv
  rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast cert.value_le_growth (args n kd kp) (hSafe n kd kp hv)
    (M n kd kp) (hargs n kd kp hv)

#print axioms EvaluatorBudget.value_le_growth
#print axioms EvaluatorBudget.value_exponential
end SchurFormal.NativeControl.Compiler
