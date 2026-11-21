module
public import Schur.NativeKernelEvaluatorBounds
public import Schur.NativeLiteralBudget
public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
variable {value : (Fin 3 → ℕ) → ℕ} {safe : (Fin 3 → ℕ) → Prop} {cost : (Fin 3 → ℕ) → ℕ}

structure EvaluatorBudget (ev : Evaluator value safe cost) where
  growth : (Fin 3 → ℕ) → ℕ → ℕ
  lower : ∀args M,M ≤ growth args M
  cap : ∀args,safe args →
    ∀{n cap : ℕ}(A : Matrix (Fin n) (Fin n) ℂ)(tape : Fin cap → Bool)
      (s : MachineState ev.program),
      s.pc=0 → s.status=.running →
      (∀i,s.naturals (inputRegister ev.program i)=args i) →
      ∀M,(∀r,s.naturals r ≤ M) →
        ∀t,∀r,(runFrom ev.program A tape s t).naturals r ≤ growth args M

@[expose] noncomputable def staticBudgetBase (P : Program) (M : ℕ) : ℕ :=
  max 2 (max M (nativeLiteralBudget P))

@[expose] noncomputable def staticEvaluatorBudget (ev : Evaluator value safe cost)
    (hpure : ∀pc,NativeOnly (ev.program.code pc)) (T : ℕ)
    (hT : ∀args,safe args → cost args ≤ T) : EvaluatorBudget ev where
  growth := fun _ M=>(staticBudgetBase ev.program M)^(2^T)
  lower := by
    intro args M
    have hm : M ≤ staticBudgetBase ev.program M := by unfold staticBudgetBase;omega
    exact hm.trans (Nat.le_self_pow (by positivity : 2^T ≠ 0) _)
  cap := by
    intro args hSafe n cap A tape s hpc hs hargs M hM
    apply fixedEvaluator_all_naturals_bound ev hpure args hSafe T (hT args hSafe)
      A tape s hpc hs hargs (staticBudgetBase ev.program M)
    · unfold staticBudgetBase
      omega
    · intro pc dst k next hc
      have h:=nativeLiteralBudget_spec ev.program pc dst k next hc
      unfold staticBudgetBase
      omega
    · intro r
      have h:=hM r
      unfold staticBudgetBase
      omega

@[expose] noncomputable def kernelBudgetBase (K : NativeKernel value safe cost)
    (budget : (Fin 3 → ℕ) → ℕ) (args : Fin 3 → ℕ) (M : ℕ) : ℕ :=
  max 2 (max M (max (nativeLiteralBudget (kernelProgram K)) (budget args)))

@[expose] noncomputable def kernelEvaluatorBudget (K : NativeKernel value safe cost)
    (budget : (Fin 3 → ℕ) → ℕ) (hcap : KernelNatCap K budget) :
    EvaluatorBudget (kernelEvaluator K) where
  growth := fun args M=>((kernelBudgetBase K budget args M)^32)^8
  lower := by
    intro args M
    have hm : M ≤ kernelBudgetBase K budget args M := by unfold kernelBudgetBase;omega
    exact (hm.trans (Nat.le_self_pow (by decide : 32 ≠ 0) _)).trans
      (Nat.le_self_pow (by decide : 8 ≠ 0) _)
  cap := by
    intro args hSafe n cap A tape s hpc hs hargs M hM
    apply kernelEvaluator_all_naturals_bound K budget hcap args hSafe A tape s hpc hs hargs
      (kernelBudgetBase K budget args M)
    · unfold kernelBudgetBase
      omega
    · intro pc dst k next hc
      have h:=nativeLiteralBudget_spec (kernelProgram K) pc dst k next hc
      unfold kernelBudgetBase
      omega
    · intro r
      have h:=hM r
      unfold kernelBudgetBase
      omega
    · unfold kernelBudgetBase
      omega

@[expose] def EvaluatorBudget.weaken {ev : Evaluator value safe cost}
    (cert : EvaluatorBudget ev)
    (safe' : (Fin 3 → ℕ) → Prop) (cost' : (Fin 3 → ℕ) → ℕ)
    (hsafe : ∀args,safe' args → safe args)
    (hcost : ∀args,safe' args → cost args ≤ cost' args) :
    EvaluatorBudget (ev.weaken safe' cost' hsafe hcost) where
  growth := cert.growth
  lower := cert.lower
  cap := by
    intro args hSafe n cap A tape s hpc hs hargs M hM
    exact cert.cap args (hsafe args hSafe) A tape s hpc hs hargs M hM

@[expose] def EvaluatorBudget.revalue
    {w : (Fin 3 → ℕ) → ℕ} {ev : Evaluator value safe cost}
    (cert : EvaluatorBudget ev) (hvalue : ∀args,value args=w args) :
    EvaluatorBudget (ev.revalue hvalue) where
  growth := cert.growth
  lower := cert.lower
  cap := cert.cap

#print axioms staticEvaluatorBudget
#print axioms kernelEvaluatorBudget
#print axioms EvaluatorBudget.weaken
#print axioms EvaluatorBudget.revalue
end SchurFormal.NativeControl.Compiler
