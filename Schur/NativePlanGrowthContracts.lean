module
public import Schur.NativeCircuitCompilerPlanBudget
public import Schur.NativeNodeBudgetGrowth
public import Schur.NativeEvaluatorValueBound
public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational ControlGrowth
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

theorem natExponential_of_le {f g:ℕ→ℕ→ℕ→ℕ}
    (hg:NatExponentialBound g) (hfg:∀n kd kp,Valid n kd kp → f n kd kp ≤ g n kd kp) :
    NatExponentialBound f := by
  apply exponential_domination hg
  intro n kd kp hv
  rw [abs_of_nonneg (Nat.cast_nonneg _),abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hfg n kd kp hv

theorem TableEvaluatorBudget.transform_le_growth {B:ℕ}
    {transform:(Fin B→ℕ)→Fin B→ℕ} {safe:(Fin B→ℕ)→Prop} {cost:(Fin B→ℕ)→ℕ}
    {ev:TableEvaluator B transform safe cost} (cert:TableEvaluatorBudget ev)
    (values:Fin B→ℕ) (hSafe:safe values) (M:ℕ) (hvalues:∀i,values i ≤ M) :
    ∀i,transform values i ≤ cert.growth values M := by
  let s:MachineState ev.program:=
    {SchurFormal.initialState ev.program 0 0 0 with
      naturals:=fun r=>if h:r.val<B then values ⟨r.val,h⟩ else 0}
  let A:Matrix (Fin 0) (Fin 0) ℂ:=0
  let tape:Fin 0→Bool:=Fin.elim0
  have hsValues:∀i,s.naturals (tableRegister ev.program B ev.tableFits i)=values i := by
    intro i
    change (if h:i.val<B then values ⟨i.val,h⟩ else 0)=values i
    simp [i.isLt]
  have hsBound:∀r,s.naturals r ≤ M := by
    intro r
    dsimp only [s]
    split_ifs
    · exact hvalues _
    · omega
  obtain ⟨steps,hsteps,hret⟩:=ev.correct values hSafe A tape s rfl rfl hsValues
  intro i
  have hcap:=cert.cap values hSafe A tape s rfl rfl hsValues M hsBound steps
    (tableRegister ev.program B ev.tableFits i)
  rw [hret.values i] at hcap
  exact hcap

@[expose] def NodeGrowthContract {e:Expr} (ev:NodeEvaluator e) (cert:EvaluatorContract ev) : Prop :=
  ∀(args:ℕ→ℕ→ℕ→Fin 3→ℕ) (M:ℕ→ℕ→ℕ→ℕ),NatExponentialBound M →
    (∀i,NatExponentialBound (fun n kd kp=>args n kd kp i)) →
    LinearBound (fun n kd kp=>Expr.cost (args n kd kp) e) →
      NatExponentialBound (fun n kd kp=>cert.budget.growth (args n kd kp) (M n kd kp))

theorem inputNodeContract_growth (i:Fin 3) :
    NodeGrowthContract (inputNodeEvaluator i) (inputNodeContract i) := by
  intro args M hM hargs hCost
  exact inputNodeBudget_growth args M hM i

theorem literalNodeContract_growth (k:ℕ) :
    NodeGrowthContract (literalNodeEvaluator k) (literalNodeContract k) := by
  intro args M hM hargs hCost
  exact literalNodeBudget_growth args M hM k

theorem addNodeContract_growth (i j:Fin 3) :
    NodeGrowthContract (addNodeEvaluator i j) (addNodeContract i j) := by
  intro args M hM hargs hCost
  exact addNodeBudget_growth args M hM i j

theorem subNodeContract_growth (i j:Fin 3) :
    NodeGrowthContract (subNodeEvaluator i j) (subNodeContract i j) := by
  intro args M hM hargs hCost
  exact subNodeBudget_growth args M hM i j

theorem mulNodeContract_growth (i j:Fin 3) :
    NodeGrowthContract (mulNodeEvaluator i j) (mulNodeContract i j) := by
  intro args M hM hargs hCost
  exact mulNodeBudget_growth args M hM i j

theorem powerNodeContract_growth (k:ℕ) :
    NodeGrowthContract (powerNodeEvaluator k) (powerNodeContract k) := by
  intro args M hM hargs hCost
  exact powerNodeBudget_growth args M hM k

theorem compareNodeContract_growth  :
    NodeGrowthContract (compareNodeEvaluator) (compareNodeContract) := by
  intro args M hM hargs hCost
  exact compareNodeBudget_growth args M hM

theorem selectNodeContract_growth  :
    NodeGrowthContract (selectNodeEvaluator) (selectNodeContract) := by
  intro args M hM hargs hCost
  exact selectNodeBudget_growth args M hM

theorem powerTwoNodeContract_growth  :
    NodeGrowthContract (powerTwoNodeEvaluator) (powerTwoNodeContract) := by
  intro args M hM hargs hCost
  exact powerTwoNodeBudget_growth args M hM hargs hCost

theorem sqrtNodeContract_growth  :
    NodeGrowthContract (sqrtNodeEvaluator) (sqrtNodeContract) := by
  intro args M hM hargs hCost
  exact sqrtNodeBudget_growth args M hM hargs

theorem rootNodeContract_growth (k:ℕ) :
    NodeGrowthContract (rootNodeEvaluator k) (rootNodeContract k) := by
  intro args M hM hargs hCost
  exact rootNodeBudget_growth args M hM k hargs

@[expose] def CircuitPlan.GrowthContracts {B next nodes} (plan:CircuitPlan B next nodes) :
    plan.Contracts→Prop :=
  match plan with
  | .nil _=>fun _=>True
  | .cons _ _ _ _ _ _ ev rest=>fun cert=>NodeGrowthContract ev cert.1 ∧ rest.GrowthContracts cert.2

#print axioms natExponential_of_le
#print axioms TableEvaluatorBudget.transform_le_growth
#print axioms inputNodeContract_growth
#print axioms literalNodeContract_growth
#print axioms addNodeContract_growth
#print axioms subNodeContract_growth
#print axioms mulNodeContract_growth
#print axioms powerNodeContract_growth
#print axioms compareNodeContract_growth
#print axioms selectNodeContract_growth
#print axioms powerTwoNodeContract_growth
#print axioms sqrtNodeContract_growth
#print axioms rootNodeContract_growth
end SchurFormal.NativeControl.Compiler
