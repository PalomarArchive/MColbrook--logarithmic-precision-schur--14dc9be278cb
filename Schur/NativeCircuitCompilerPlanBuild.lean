module
public import Schur.NativeCircuitCompilerPlan
public import Schur.NativeCircuitSafety

public section
namespace SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def CircuitPlan.ofProviders
    (B next : ℕ) (nodes : List CircuitNode)
    (hlower : 3 ≤ next) (hfit : next+nodes.length ≤ B)
    (hbefore : CircuitBefore next nodes)
    (providers : ∀node∈nodes,NodeEvaluator node.formula) : CircuitPlan B next nodes :=
  match nodes with
  | [] => .nil next
  | node::nodes =>
    .cons next node nodes (by simp only [List.length_cons] at hfit;omega) hlower
      (fun i=>(hbefore.1 i).trans_le (by omega))
      (providers node (by simp))
      (CircuitPlan.ofProviders B (next+1) nodes (by omega) (by simp only [List.length_cons] at hfit;omega)
        hbefore.2 (fun q hq=>providers q (by simp [hq])))

@[expose] noncomputable def ValueTableCertificate (table : ℕ → ℕ) (next : ℕ) :
    List CircuitNode → Prop
  | [] => True
  | node::nodes =>
    (∀i,node.sources i < next) ∧
    eval (fun i=>table (node.sources i)) node.formula=table next ∧
    Expr.Safe (fun i=>table (node.sources i)) node.formula ∧
    ValueTableCertificate table (next+1) nodes

@[expose] noncomputable def tableCircuitCost (table : ℕ → ℕ) : List CircuitNode → ℕ
  | [] => 0
  | node::nodes =>
    5*Expr.cost (fun i=>table (node.sources i)) node.formula+8+tableCircuitCost table nodes

theorem valueTableCertificate_of_source (table : ℕ → Expr) (args : Fin 3 → ℕ)
    (next : ℕ) (nodes : List AnnotatedNode)
    (hc : TableCertificates table next nodes) (hs : SafeCircuit table args nodes) :
    ValueTableCertificate (fun r=>eval args (table r)) next (nodes.map AnnotatedNode.toCircuitNode) := by
  induction nodes generalizing next with
  | nil => trivial
  | cons node nodes ih =>
    exact ⟨hc.1,(hc.2.2.1 args).trans (congrArg (eval args) hc.2.1),hs.1,
      ih (next+1) hc.2.2.2 hs.2⟩

theorem CircuitPlan.safe_and_cost_of_certificate {B next nodes}
    (plan : CircuitPlan B next nodes) (table : ℕ → ℕ) (values : Fin B → ℕ)
    (hc : ValueTableCertificate table next nodes)
    (hvalues : ∀i:Fin B,i.val<next → values i=table i.val) :
    plan.Safe values ∧ plan.cost values=tableCircuitCost table nodes := by
  induction plan generalizing values with
  | nil next => exact ⟨trivial,rfl⟩
  | cons next node nodes hnext hlower hsources ev rest ih =>
    have hargs : (fun i=>values ⟨node.sources i,hsources i⟩)=fun i=>table (node.sources i) := by
      funext i
      exact hvalues _ (hc.1 i)
    have hnextValues : ∀i:Fin B,i.val<next+1 →
        CircuitPlan.step node next hnext hsources values i=table i.val := by
      intro i hi
      by_cases heq:i.val=next
      · have heqFin : i=⟨next,hnext⟩ := Fin.ext heq
        subst i
        simpa only [CircuitPlan.step,Function.update_self,hargs] using hc.2.1
      · have hlt:i.val<next := by omega
        have hne : i ≠ (⟨next,hnext⟩ : Fin B) := by
          intro h
          exact heq (congrArg Fin.val h)
        simpa [CircuitPlan.step,hne] using hvalues i hlt
    have ht:=ih (CircuitPlan.step node next hnext hsources values) hc.2.2.2 hnextValues
    constructor
    · exact ⟨by simpa only [hargs] using hc.2.2.1,ht.1⟩
    · simp only [CircuitPlan.cost,hargs,ht.2,tableCircuitCost]
      omega

#print axioms CircuitPlan.ofProviders
#print axioms valueTableCertificate_of_source
#print axioms CircuitPlan.safe_and_cost_of_certificate
end SchurFormal.NativeControl.Compiler
