module
public import Schur.NativeExpressionCostTree
public import Schur.NativeCircuitCertificates
public section
namespace SchurFormal.NativeControl
open ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def AllNodeProperties (property : AnnotatedNode→Prop) :
    List AnnotatedNode→Prop
  | [] => True
  | node::nodes => property node ∧ AllNodeProperties property nodes

theorem allNodeProperties_iff (property : AnnotatedNode→Prop) (nodes : List AnnotatedNode) :
    AllNodeProperties property nodes ↔ ∀ node∈nodes,property node := by
  induction nodes <;> simp_all [AllNodeProperties]

@[expose] noncomputable def NodeCostLinear (table : ℕ→Expr) (node : AnnotatedNode) : Prop :=
  LinearBound (fun n kd kp =>
    Expr.cost (fun i=>eval (inputData n kd kp) (table (node.sources i))) node.formula)

@[expose] noncomputable def circuitCost (table : ℕ→Expr) (args : Fin 3→ℕ) :
    List AnnotatedNode→ℕ
  | [] => 0
  | node::nodes => Expr.cost (fun i=>eval args (table (node.sources i))) node.formula+
      circuitCost table args nodes

theorem circuitCost_linear (table : ℕ→Expr) (nodes : List AnnotatedNode)
    (hc : AllNodeProperties (NodeCostLinear table) nodes) :
    LinearBound (fun n kd kp=>circuitCost table (inputData n kd kp) nodes) := by
  induction nodes with
  | nil => exact linear_const 0
  | cons node nodes ih => exact linear_add hc.1 (ih hc.2)

end SchurFormal.NativeControl
