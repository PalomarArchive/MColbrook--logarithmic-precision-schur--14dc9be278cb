module
public import Schur.NativeCircuitCertificates
public section
namespace SchurFormal.NativeControl
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def TableCertificates (table : ℕ → Expr) (next : ℕ) :
    List AnnotatedNode → Prop
  | [] => True
  | node :: nodes =>
      (∀ i, node.sources i < next) ∧
      node.meaning = table next ∧
      (∀ args, node.evaluate (fun r => eval args (table r)) = eval args node.meaning) ∧
      TableCertificates table (next+1) nodes

theorem tableCertificates_before (table : ℕ → Expr) (next : ℕ) (nodes : List AnnotatedNode)
    (hc : TableCertificates table next nodes) :
    CircuitBefore next (nodes.map AnnotatedNode.toCircuitNode) := by
  induction nodes generalizing next with
  | nil => trivial
  | cons node nodes ih =>
      exact ⟨hc.1,ih _ hc.2.2.2⟩

theorem tableCertificates_certificate (table exprs : ℕ → Expr) (next : ℕ)
    (nodes : List AnnotatedNode) (hc : TableCertificates table next nodes)
    (hinit : ∀ r < next, exprs r = table r) :
    CircuitCertificate exprs next nodes := by
  induction nodes generalizing exprs next with
  | nil => trivial
  | cons node nodes ih =>
      rcases hc with ⟨hbefore,hmeaning,hlocal,htail⟩
      constructor
      · intro args
        have hargs : (fun i => eval args (exprs (node.sources i))) =
            (fun i => eval args (table (node.sources i))) := by
          funext i
          rw [hinit _ (hbefore i)]
        change eval (fun i => eval args (exprs (node.sources i))) node.formula = _
        rw [hargs]
        exact hlocal args
      · apply ih _ _ htail
        intro r hr
        by_cases heq : r = next
        · subst r
          simpa using hmeaning
        · have hr' : r < next := by omega
          simpa [Function.update_apply,heq] using hinit r hr'

theorem tableCertificates_result (table : ℕ → Expr) (nodes : List AnnotatedNode)
    (hc : TableCertificates table 3 nodes)
    (hinit : ∀ r < 3, inputSyntax r = table r)
    (args : Fin 3 → ℕ) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) =
      (fun r => eval args (circuitAnnotations inputSyntax 3 nodes r)) :=
  certificate_from_inputs nodes (tableCertificates_certificate table _ _ nodes hc hinit) args


theorem tableCertificates_annotations (table exprs : ℕ → Expr) (next : ℕ)
    (nodes : List AnnotatedNode) (hc : TableCertificates table next nodes)
    (hinit : ∀ r < next, exprs r = table r) :
    ∀ r < next+nodes.length, circuitAnnotations exprs next nodes r = table r := by
  induction nodes generalizing exprs next with
  | nil => simpa only [List.length_nil,Nat.add_zero,circuitAnnotations] using hinit
  | cons node nodes ih =>
      rcases hc with ⟨hbefore,hmeaning,hlocal,htail⟩
      simp only [List.length_cons,circuitAnnotations]
      rw [show next+(nodes.length+1) = next+1+nodes.length by omega]
      apply ih _ _ htail
      intro r hr
      by_cases heq : r = next
      · subst r
        simpa using hmeaning
      · have hr' : r < next := by omega
        simpa [Function.update_apply,heq] using hinit r hr'

theorem tableCertificates_values (table : ℕ → Expr) (nodes : List AnnotatedNode)
    (hc : TableCertificates table 3 nodes)
    (hinit : ∀ r < 3, inputSyntax r = table r)
    (args : Fin 3 → ℕ) (r : ℕ) (hr : r < 3+nodes.length) :
    evaluateCircuit (inputValues args) 3 (nodes.map AnnotatedNode.toCircuitNode) r =
      eval args (table r) := by
  rw [congrFun (tableCertificates_result table nodes hc hinit args) r,
    tableCertificates_annotations table inputSyntax 3 nodes hc hinit r hr]

end SchurFormal.NativeControl
