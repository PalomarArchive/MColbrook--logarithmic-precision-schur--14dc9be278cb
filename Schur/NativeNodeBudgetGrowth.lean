module
public import Schur.NativeBudgetGrowth
public section
namespace SchurFormal.NativeControl.Compiler
open ControlGrowth
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

variable (args : ℕ → ℕ → ℕ → Fin 3 → ℕ) (M : ℕ → ℕ → ℕ → ℕ)
  (hM : NatExponentialBound M)
include hM

theorem inputNodeBudget_growth (i : Fin 3) :
    NatExponentialBound (fun n kd kp=>(inputNodeBudget i).growth (args n kd kp) (M n kd kp)) :=
  staticEvaluatorBudget_growth _ _ _ _ args M hM

theorem literalNodeBudget_growth (k : ℕ) :
    NatExponentialBound (fun n kd kp=>(literalNodeBudget k).growth (args n kd kp) (M n kd kp)) :=
  staticEvaluatorBudget_growth _ _ _ _ args M hM

theorem addNodeBudget_growth (i j : Fin 3) :
    NatExponentialBound (fun n kd kp=>(addNodeBudget i j).growth (args n kd kp) (M n kd kp)) :=
  staticEvaluatorBudget_growth _ _ _ _ args M hM

theorem subNodeBudget_growth (i j : Fin 3) :
    NatExponentialBound (fun n kd kp=>(subNodeBudget i j).growth (args n kd kp) (M n kd kp)) :=
  staticEvaluatorBudget_growth _ _ _ _ args M hM

theorem mulNodeBudget_growth (i j : Fin 3) :
    NatExponentialBound (fun n kd kp=>(mulNodeBudget i j).growth (args n kd kp) (M n kd kp)) :=
  staticEvaluatorBudget_growth _ _ _ _ args M hM

theorem powerNodeBudget_growth (k : ℕ) :
    NatExponentialBound (fun n kd kp=>(powerNodeBudget k).growth (args n kd kp) (M n kd kp)) :=
  staticEvaluatorBudget_growth _ _ _ _ args M hM

theorem compareNodeBudget_growth  :
    NatExponentialBound (fun n kd kp=>(compareNodeBudget).growth (args n kd kp) (M n kd kp)) :=
  staticEvaluatorBudget_growth _ _ _ _ args M hM

theorem selectNodeBudget_growth  :
    NatExponentialBound (fun n kd kp=>(selectNodeBudget).growth (args n kd kp) (M n kd kp)) :=
  staticEvaluatorBudget_growth _ _ _ _ args M hM

theorem powerTwoNodeBudget_growth
    (hargs : ∀i,NatExponentialBound (fun n kd kp=>args n kd kp i))
    (hCost : LinearBound (fun n kd kp=>
      Expr.cost (args n kd kp) (.powerTwo (.input 0)))) :
    NatExponentialBound (fun n kd kp=>powerTwoNodeBudget.growth (args n kd kp) (M n kd kp)) := by
  have hlin : LinearBound (fun n kd kp=>args n kd kp 0) := by
    apply linear_domination hCost
    intro n kd kp hv
    simp only [Expr.cost,eval]
    omega
  have hbudget:=natExponential_add
    (natExponential_add (hargs 0) (natExponential_const 2)) (natExponential_two_pow hlin)
  exact kernelEvaluatorBudget_growth powerTwoKernel _ powerTwoKernel_natCap args M hM hbudget

theorem sqrtNodeBudget_growth
    (hargs : ∀i,NatExponentialBound (fun n kd kp=>args n kd kp i)) :
    NatExponentialBound (fun n kd kp=>sqrtNodeBudget.growth (args n kd kp) (M n kd kp)) := by
  have hbudget:=natExponential_pow (natExponential_add (hargs 0) (natExponential_const 2)) 2
  exact kernelEvaluatorBudget_growth ceilingSqrtKernel _ ceilingSqrtKernel_natCap args M hM hbudget

theorem rootNodeBudget_growth (k : ℕ)
    (hargs : ∀i,NatExponentialBound (fun n kd kp=>args n kd kp i)) :
    NatExponentialBound (fun n kd kp=>(rootNodeBudget k).growth (args n kd kp) (M n kd kp)) := by
  have hbudget:=natExponential_mul
    (natExponential_mul (natExponential_const (2^k)) (hargs 0))
    (natExponential_add (hargs 1) (natExponential_const 1))
  exact kernelEvaluatorBudget_growth (rootExponentKernel k) _ (rootExponentKernel_natCap k)
    args M hM hbudget

#print axioms inputNodeBudget_growth
#print axioms literalNodeBudget_growth
#print axioms addNodeBudget_growth
#print axioms subNodeBudget_growth
#print axioms mulNodeBudget_growth
#print axioms powerNodeBudget_growth
#print axioms compareNodeBudget_growth
#print axioms selectNodeBudget_growth
#print axioms powerTwoNodeBudget_growth
#print axioms sqrtNodeBudget_growth
#print axioms rootNodeBudget_growth
end SchurFormal.NativeControl.Compiler
