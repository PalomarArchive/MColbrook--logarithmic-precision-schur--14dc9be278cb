module
public import Schur.NativeCircuitCompilerNodeExecution
public import Schur.NativeCircuitCompilerSequenceExecution
public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

inductive CircuitPlan (B : ℕ) : ℕ → List CircuitNode → Type where
  | nil (next : ℕ) : CircuitPlan B next []
  | cons (next : ℕ) (node : CircuitNode) (nodes : List CircuitNode)
      (hnext : next < B) (hlower : 3 ≤ next)
      (hsources : ∀i,node.sources i < B)
      (evaluator : NodeEvaluator node.formula)
      (rest : CircuitPlan B (next+1) nodes) :
      CircuitPlan B next (node::nodes)

@[expose] def CircuitPlan.sourceIndices {B : ℕ}
    (node : CircuitNode) (hsources : ∀i,node.sources i < B) : Fin 3 → Fin B :=
  fun i=>⟨node.sources i,hsources i⟩

@[expose] noncomputable def CircuitPlan.step {B : ℕ}
    (node : CircuitNode) (next : ℕ) (hnext : next < B)
    (hsources : ∀i,node.sources i < B) (values : Fin B → ℕ) : Fin B → ℕ :=
  Function.update values ⟨next,hnext⟩
    (eval (fun i=>values ⟨node.sources i,hsources i⟩) node.formula)

@[expose] noncomputable def CircuitPlan.transform {B next nodes} (plan : CircuitPlan B next nodes) :
    (Fin B → ℕ) → Fin B → ℕ :=
  match plan with
  | .nil _ => fun values=>values
  | .cons next node nodes hnext hlower hsources ev rest =>
    fun values=>rest.transform (step node next hnext hsources values)

@[expose] noncomputable def CircuitPlan.Safe {B next nodes} (plan : CircuitPlan B next nodes) :
    (Fin B → ℕ) → Prop :=
  match plan with
  | .nil _ => fun _=>True
  | .cons next node nodes hnext hlower hsources ev rest =>
    fun values=>Expr.Safe (fun i=>values ⟨node.sources i,hsources i⟩) node.formula ∧
      rest.Safe (step node next hnext hsources values)

@[expose] noncomputable def CircuitPlan.cost {B next nodes} (plan : CircuitPlan B next nodes) :
    (Fin B → ℕ) → ℕ :=
  match plan with
  | .nil _ => fun _=>0
  | .cons next node nodes hnext hlower hsources ev rest =>
    fun values=>5*Expr.cost (fun i=>values ⟨node.sources i,hsources i⟩) node.formula+6+
      rest.cost (step node next hnext hsources values)+2

@[expose] noncomputable def CircuitPlan.compile {B next nodes} (hB : 3 ≤ B)
    (plan : CircuitPlan B next nodes) : TableEvaluator B plan.transform plan.Safe plan.cost :=
  match plan with
  | .nil _ => tableIdentityEvaluator B hB
  | .cons next node nodes hnext hlower hsources ev rest =>
    sequenceEvaluator (f := CircuitPlan.step node next hnext hsources) (g := rest.transform) hB
      (nodeTableEvaluator B hB ev (fun i=>⟨node.sources i,hsources i⟩) ⟨next,hnext⟩ hlower)
      (rest.compile hB)

@[expose] def extendTable {B : ℕ} (values : Fin B → ℕ) (r : ℕ) : ℕ :=
  if h:r<B then values ⟨r,h⟩ else 0

theorem extendTable_update {B : ℕ} (values : Fin B → ℕ) (next : ℕ)
    (hnext : next < B) (v : ℕ) :
    extendTable (Function.update values ⟨next,hnext⟩ v)=Function.update (extendTable values) next v := by
  funext r
  by_cases hr:r<B
  · by_cases heq:r=next
    · subst r
      simp [extendTable,hnext]
    · have hfin : (⟨r,hr⟩ : Fin B) ≠ ⟨next,hnext⟩ := by
        intro h
        exact heq (congrArg Fin.val h)
      simp [extendTable,hr,heq,hfin]
  · have hne:r ≠ next := by omega
    simp [extendTable,hr,hne]

theorem CircuitPlan.extend_step {B next : ℕ} (node : CircuitNode)
    (hnext : next < B) (hsources : ∀i,node.sources i < B) (values : Fin B → ℕ) :
    extendTable (CircuitPlan.step node next hnext hsources values)=
      Function.update (extendTable values) next (node.evaluate (extendTable values)) := by
  rw [CircuitPlan.step,extendTable_update]
  congr 1
  unfold CircuitNode.evaluate
  congr 1
  funext i
  simp [extendTable,hsources i]

theorem CircuitPlan.transform_spec {B next nodes} (plan : CircuitPlan B next nodes)
    (values : Fin B → ℕ) :
    extendTable (plan.transform values)=evaluateCircuit (extendTable values) next nodes := by
  induction plan generalizing values with
  | nil next => rfl
  | cons next node nodes hnext hlower hsources ev rest ih =>
    simp only [CircuitPlan.transform]
    rw [ih,CircuitPlan.extend_step]
    rfl

#print axioms CircuitPlan.compile
#print axioms extendTable_update
#print axioms CircuitPlan.extend_step
#print axioms CircuitPlan.transform_spec
end SchurFormal.NativeControl.Compiler
