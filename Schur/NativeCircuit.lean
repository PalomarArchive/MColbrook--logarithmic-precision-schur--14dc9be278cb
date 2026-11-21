module
public import Schur.NativeExpressionResources
public section
namespace SchurFormal.NativeControl
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def Expr.substitute (vars : Fin 3 → Expr) : Expr → Expr
  | .input i => vars i
  | .literal k => .literal k
  | .add p q => .add (p.substitute vars) (q.substitute vars)
  | .sub p q => .sub (p.substitute vars) (q.substitute vars)
  | .mul p q => .mul (p.substitute vars) (q.substitute vars)
  | .power k p => .power k (p.substitute vars)
  | .chooseLE p q yes no =>
      .chooseLE (p.substitute vars) (q.substitute vars) (yes.substitute vars) (no.substitute vars)
  | .powerTwo p => .powerTwo (p.substitute vars)
  | .ceilingSquareRoot p => .ceilingSquareRoot (p.substitute vars)
  | .rootExponent k num den => .rootExponent k (num.substitute vars) (den.substitute vars)

theorem Expr.eval_substitute (args : Fin 3 → ℕ) (vars : Fin 3 → Expr) (e : Expr) :
    eval args (e.substitute vars) = eval (fun i => eval args (vars i)) e := by
  induction e <;> simp_all only [Expr.substitute,eval]

theorem Expr.safe_substitute (args : Fin 3 → ℕ) (vars : Fin 3 → Expr)
    (hvars : ∀ i, Expr.Safe args (vars i)) (e : Expr) :
    Expr.Safe args (e.substitute vars) ↔ Expr.Safe (fun i => eval args (vars i)) e := by
  induction e <;> simp_all only [Expr.substitute,Expr.Safe,Expr.eval_substitute]

structure CircuitNode where
  formula : Expr
  sources : Fin 3 → ℕ

@[expose] def CircuitNode.expand (exprs : ℕ → Expr) (node : CircuitNode) : Expr :=
  node.formula.substitute (fun i => exprs (node.sources i))
@[expose] noncomputable def CircuitNode.evaluate (values : ℕ → ℕ) (node : CircuitNode) : ℕ :=
  eval (fun i => values (node.sources i)) node.formula

@[expose] def expandCircuit (exprs : ℕ → Expr) (next : ℕ) : List CircuitNode → ℕ → Expr
  | [] => exprs
  | node :: nodes =>
      expandCircuit (Function.update exprs next (node.expand exprs)) (next+1) nodes
@[expose] noncomputable def evaluateCircuit (values : ℕ → ℕ) (next : ℕ) : List CircuitNode → ℕ → ℕ
  | [] => values
  | node :: nodes =>
      evaluateCircuit (Function.update values next (node.evaluate values)) (next+1) nodes

theorem evaluate_update (args : Fin 3 → ℕ) (exprs : ℕ → Expr)
    (index : ℕ) (e : Expr) :
    (fun r => eval args (Function.update exprs index e r)) =
      Function.update (fun r => eval args (exprs r)) index (eval args e) := by
  classical
  funext r
  by_cases h : r = index <;> simp [h]

theorem evaluate_expanded_circuit (args : Fin 3 → ℕ)
    (exprs : ℕ → Expr) (next : ℕ) (nodes : List CircuitNode) :
    (fun r => eval args (expandCircuit exprs next nodes r)) =
      evaluateCircuit (fun r => eval args (exprs r)) next nodes := by
  induction nodes generalizing exprs next with
  | nil => rfl
  | cons node nodes ih =>
      simp only [expandCircuit,evaluateCircuit]
      rw [ih,evaluate_update]
      simp only [CircuitNode.expand,CircuitNode.evaluate,Expr.eval_substitute]

@[expose] def CircuitBefore (next : ℕ) : List CircuitNode → Prop
  | [] => True
  | node :: nodes => (∀ i, node.sources i < next) ∧ CircuitBefore (next+1) nodes

@[expose] def inputSyntax (r : ℕ) : Expr :=
  if h : r < 3 then .input ⟨r,h⟩ else .literal 0
@[expose] def inputValues (args : Fin 3 → ℕ) (r : ℕ) : ℕ :=
  if h : r < 3 then args ⟨r,h⟩ else 0

theorem evaluate_input_exprs (args : Fin 3 → ℕ) :
    (fun r => eval args (inputSyntax r)) = inputValues args := by
  funext r
  unfold inputSyntax inputValues
  split <;> rfl

theorem evaluate_circuit_from_inputs (args : Fin 3 → ℕ) (nodes : List CircuitNode) (r : ℕ) :
    eval args (expandCircuit inputSyntax 3 nodes r) =
      evaluateCircuit (inputValues args) 3 nodes r := by
  have h := evaluate_expanded_circuit args inputSyntax 3 nodes
  rw [evaluate_input_exprs] at h
  exact congrFun h r

end SchurFormal.NativeControl
