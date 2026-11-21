module
public import Schur.NativeNodeBudgets
public import Schur.NativeExpressionResources
public section
namespace SchurFormal.NativeControl.Compiler
open ControlGrowth
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

@[expose] def NatExponentialBound (f : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ExponentialBound (fun n kd kp=>(f n kd kp : ℝ))

theorem natExponential_const (c : ℕ) : NatExponentialBound (fun _ _ _=>c) :=
  exponential_const c

theorem natExponential_add {f g : ℕ → ℕ → ℕ → ℕ}
    (hf : NatExponentialBound f) (hg : NatExponentialBound g) :
    NatExponentialBound (fun n kd kp=>f n kd kp+g n kd kp) := by
  simpa only [NatExponentialBound,Nat.cast_add] using exponential_add hf hg

theorem natExponential_mul {f g : ℕ → ℕ → ℕ → ℕ}
    (hf : NatExponentialBound f) (hg : NatExponentialBound g) :
    NatExponentialBound (fun n kd kp=>f n kd kp*g n kd kp) := by
  simpa only [NatExponentialBound,Nat.cast_mul] using exponential_mul hf hg

theorem natExponential_pow {f : ℕ → ℕ → ℕ → ℕ}
    (hf : NatExponentialBound f) (k : ℕ) :
    NatExponentialBound (fun n kd kp=>f n kd kp^k) := by
  simpa only [NatExponentialBound,Nat.cast_pow] using exponential_pow hf k

theorem natExponential_max {f g : ℕ → ℕ → ℕ → ℕ}
    (hf : NatExponentialBound f) (hg : NatExponentialBound g) :
    NatExponentialBound (fun n kd kp=>max (f n kd kp) (g n kd kp)) := by
  apply exponential_domination (exponential_add hf hg)
  intro n kd kp hv
  rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (by positivity)]
  exact_mod_cast (show max (f n kd kp) (g n kd kp) ≤ f n kd kp+g n kd kp by omega)

theorem natExponential_two_pow {f : ℕ → ℕ → ℕ → ℕ}
    (hf : LinearBound f) :
    NatExponentialBound (fun n kd kp=>2^(f n kd kp)) := by
  obtain ⟨C,hC⟩:=hf
  refine ⟨C,fun n kd kp hv=>?_⟩
  change |((2^(f n kd kp) : ℕ) : ℝ)| ≤ (2 : ℝ)^(C*inputScale n kd kp)
  rw [abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_pow,Nat.cast_ofNat]
  exact pow_le_pow_right₀ (by norm_num) (hC n kd kp hv)

theorem staticBudgetBase_growth (P : Program) (M : ℕ → ℕ → ℕ → ℕ)
    (hM : NatExponentialBound M) :
    NatExponentialBound (fun n kd kp=>staticBudgetBase P (M n kd kp)) :=
  natExponential_max (natExponential_const 2)
    (natExponential_max hM (natExponential_const (nativeLiteralBudget P)))

theorem staticEvaluatorBudget_growth
    {value : (Fin 3 → ℕ) → ℕ} {safe : (Fin 3 → ℕ) → Prop} {cost : (Fin 3 → ℕ) → ℕ}
    (ev : Evaluator value safe cost) (hpure : ∀pc,NativeOnly (ev.program.code pc))
    (T : ℕ) (hT : ∀args,safe args → cost args ≤ T)
    (args : ℕ → ℕ → ℕ → Fin 3 → ℕ) (M : ℕ → ℕ → ℕ → ℕ)
    (hM : NatExponentialBound M) :
    NatExponentialBound (fun n kd kp=>
      (staticEvaluatorBudget ev hpure T hT).growth (args n kd kp) (M n kd kp)) :=
  natExponential_pow (staticBudgetBase_growth ev.program M hM) (2^T)

theorem kernelEvaluatorBudget_growth
    {value : (Fin 3 → ℕ) → ℕ} {safe : (Fin 3 → ℕ) → Prop} {cost : (Fin 3 → ℕ) → ℕ}
    (K : NativeKernel value safe cost) (budget : (Fin 3 → ℕ) → ℕ)
    (hcap : KernelNatCap K budget)
    (args : ℕ → ℕ → ℕ → Fin 3 → ℕ) (M : ℕ → ℕ → ℕ → ℕ)
    (hM : NatExponentialBound M)
    (hbudget : NatExponentialBound (fun n kd kp=>budget (args n kd kp))) :
    NatExponentialBound (fun n kd kp=>
      (kernelEvaluatorBudget K budget hcap).growth (args n kd kp) (M n kd kp)) :=
  natExponential_pow
    (natExponential_pow
      (natExponential_max (natExponential_const 2) (natExponential_max hM
        (natExponential_max (natExponential_const (nativeLiteralBudget (kernelProgram K))) hbudget))) 32) 8

#print axioms natExponential_const
#print axioms natExponential_add
#print axioms natExponential_mul
#print axioms natExponential_pow
#print axioms natExponential_max
#print axioms natExponential_two_pow
#print axioms staticBudgetBase_growth
#print axioms staticEvaluatorBudget_growth
#print axioms kernelEvaluatorBudget_growth
end SchurFormal.NativeControl.Compiler
