module
public import Schur.NativePlanGrowthContracts
public section
namespace SchurFormal.NativeControl.Compiler
open ControlGrowth
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

theorem nodeTableBudget_growth {e:Expr} (ev:NodeEvaluator e) (cert:EvaluatorContract ev)
    (hGrowth:NodeGrowthContract ev cert) (B:ℕ) (hB:3 ≤ B)
    (sources:Fin 3→Fin B) (dst:Fin B) (hdst:3 ≤ dst.val)
    (values:ℕ→ℕ→ℕ→Fin B→ℕ) (M:ℕ→ℕ→ℕ→ℕ) (hM:NatExponentialBound M)
    (hargs:∀i,NatExponentialBound (fun n kd kp=>values n kd kp (sources i)))
    (hCost:LinearBound (fun n kd kp=>Expr.cost (fun i=>values n kd kp (sources i)) e)) :
    NatExponentialBound (fun n kd kp=>
      (nodeTableBudget B hB ev sources dst hdst cert.budget cert.native).growth
        (values n kd kp) (M n kd kp)) := by
  let D:=fun n kd kp=>nodeBudgetBase B ev sources dst (M n kd kp)
  have hD:NatExponentialBound D:=
    staticBudgetBase_growth (nodeProgram B ev sources dst) M hM
  have hD16:=natExponential_pow hD 16
  have hInner:=hGrowth (fun n kd kp i=>values n kd kp (sources i))
    (fun n kd kp=>D n kd kp^16) hD16 hargs hCost
  exact natExponential_pow (natExponential_max hD16 hInner) 4

theorem CircuitPlan.budget_growth {B next nodes} (plan:CircuitPlan B next nodes) (hB:3 ≤ B) :
    ∀cert:plan.Contracts,plan.GrowthContracts cert →
    ∀(values:ℕ→ℕ→ℕ→Fin B→ℕ) (M:ℕ→ℕ→ℕ→ℕ),
      NatExponentialBound M →
      (∀n kd kp,Valid n kd kp → ∀r,values n kd kp r ≤ M n kd kp) →
      (∀n kd kp,Valid n kd kp → plan.Safe (values n kd kp)) →
      LinearBound (fun n kd kp=>plan.cost (values n kd kp)) →
      NatExponentialBound (fun n kd kp=>(plan.budget hB cert).growth
        (values n kd kp) (M n kd kp)) := by
  induction plan with
  | nil next=>
    intro cert hGrowth values M hM hvalues hSafe hCost
    exact hM
  | cons next node nodes hnext hlower hsources ev rest ih=>
    intro cert hGrowth values M hM hvalues hSafe hCost
    let sources:Fin 3→Fin B:=fun i=>⟨node.sources i,hsources i⟩
    let args:=fun n kd kp i=>values n kd kp (sources i)
    have hArgs:∀i,NatExponentialBound (fun n kd kp=>args n kd kp i) := by
      intro i
      exact natExponential_of_le hM (fun n kd kp hv=>hvalues n kd kp hv (sources i))
    have hRawCost:LinearBound (fun n kd kp=>Expr.cost (args n kd kp) node.formula) := by
      apply linear_domination hCost
      intro n kd kp hv
      change Expr.cost (args n kd kp) node.formula ≤
        5*Expr.cost (args n kd kp) node.formula+6+
          rest.cost (CircuitPlan.step node next hnext hsources (values n kd kp))+2
      omega
    let headBudget:=nodeTableBudget B hB ev sources ⟨next,hnext⟩ hlower cert.1.budget cert.1.native
    let nextValues:=fun n kd kp=>CircuitPlan.step node next hnext hsources (values n kd kp)
    let nextM:=fun n kd kp=>headBudget.growth (values n kd kp) (M n kd kp)
    have hNextM:NatExponentialBound nextM:=
      nodeTableBudget_growth ev cert.1 hGrowth.1 B hB sources ⟨next,hnext⟩ hlower
        values M hM hArgs hRawCost
    have hNextValues:∀n kd kp,Valid n kd kp → ∀r,nextValues n kd kp r ≤ nextM n kd kp := by
      intro n kd kp hv r
      exact headBudget.transform_le_growth (values n kd kp) (hSafe n kd kp hv).1
        (M n kd kp) (hvalues n kd kp hv) r
    have hNextSafe:∀n kd kp,Valid n kd kp → rest.Safe (nextValues n kd kp) := by
      intro n kd kp hv
      exact (hSafe n kd kp hv).2
    have hNextCost:LinearBound (fun n kd kp=>rest.cost (nextValues n kd kp)) := by
      apply linear_domination hCost
      intro n kd kp hv
      change rest.cost (nextValues n kd kp) ≤
        5*Expr.cost (args n kd kp) node.formula+6+rest.cost (nextValues n kd kp)+2
      omega
    exact ih cert.2 hGrowth.2 nextValues nextM hNextM hNextValues hNextSafe hNextCost

#print axioms nodeTableBudget_growth
#print axioms CircuitPlan.budget_growth
end SchurFormal.NativeControl.Compiler
