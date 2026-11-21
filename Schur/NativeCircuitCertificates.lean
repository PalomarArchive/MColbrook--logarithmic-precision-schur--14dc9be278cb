module
public import Schur.NativeCircuit
public section
namespace SchurFormal.NativeControl
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

structure AnnotatedNode extends CircuitNode where
  meaning : Expr

@[expose] def circuitAnnotations (exprs : ℕ → Expr) (next : ℕ) :
    List AnnotatedNode → ℕ → Expr
  | [] => exprs
  | node :: nodes =>
      circuitAnnotations (Function.update exprs next node.meaning) (next+1) nodes

@[expose] noncomputable def CircuitCertificate (exprs : ℕ → Expr) (next : ℕ) :
    List AnnotatedNode → Prop
  | [] => True
  | node :: nodes =>
      (∀ args, node.evaluate (fun r => eval args (exprs r)) = eval args node.meaning) ∧
        CircuitCertificate (Function.update exprs next node.meaning) (next+1) nodes

theorem certificate_evaluate (exprs : ℕ → Expr) (next : ℕ)
    (nodes : List AnnotatedNode) (hcert : CircuitCertificate exprs next nodes)
    (args : Fin 3 → ℕ) :
    evaluateCircuit (fun r => eval args (exprs r)) next (nodes.map AnnotatedNode.toCircuitNode) =
      (fun r => eval args (circuitAnnotations exprs next nodes r)) := by
  induction nodes generalizing exprs next with
  | nil => rfl
  | cons node nodes ih =>
      obtain ⟨hn,ht⟩ := hcert
      simp only [List.map_cons,evaluateCircuit,circuitAnnotations]
      rw [hn args]
      rw [← evaluate_update]
      exact ih _ _ ht

theorem certificate_from_inputs (nodes : List AnnotatedNode)
    (hcert : CircuitCertificate inputSyntax 3 nodes) (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) =
      (fun r => eval args (circuitAnnotations inputSyntax 3 nodes r)) := by
  rw [← evaluate_input_exprs]
  exact certificate_evaluate _ _ nodes hcert args

theorem select_flag_value (p q yes no : ℕ) :
    (if 1 ≤ (if p ≤ q then 1 else 0 : ℕ) then yes else no) =
      (if p ≤ q then yes else no) := by
  by_cases h : p ≤ q <;> simp [h]

end SchurFormal.NativeControl
