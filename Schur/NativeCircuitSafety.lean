module
public import Schur.NativeCircuitTableCertificates
public section
namespace SchurFormal.NativeControl
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def SafeCircuit (table : ℕ → Expr) (args : Fin 3 → ℕ) :
    List AnnotatedNode → Prop
  | [] => True
  | node :: nodes =>
      Expr.Safe (fun i => eval args (table (node.sources i))) node.formula ∧
        SafeCircuit table args nodes

theorem safeCircuit_iff (table : ℕ → Expr) (args : Fin 3 → ℕ) (nodes : List AnnotatedNode) :
    SafeCircuit table args nodes ↔
      ∀ node ∈ nodes, Expr.Safe (fun i => eval args (table (node.sources i))) node.formula := by
  induction nodes <;> simp_all [SafeCircuit]

end SchurFormal.NativeControl
