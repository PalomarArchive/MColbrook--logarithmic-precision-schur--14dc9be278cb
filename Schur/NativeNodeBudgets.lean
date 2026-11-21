module
public import Schur.NativeEvaluatorBudget
public import Schur.NativeExpressionCompilerNodes
public section
namespace SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def inputNodeBudget (i : Fin 3) :
    EvaluatorBudget (inputNodeEvaluator i) :=
  staticEvaluatorBudget _ (inputProgram_native i) 320 (by intro args h; exact le_rfl)

@[expose] noncomputable def literalNodeBudget (k : ℕ) :
    EvaluatorBudget (literalNodeEvaluator k) :=
  staticEvaluatorBudget _ (literalProgram_native k) 320 (by intro args h; exact le_rfl)

@[expose] noncomputable def addNodeBudget (i j : Fin 3) :
    EvaluatorBudget (addNodeEvaluator i j) :=
  staticEvaluatorBudget _ (binaryProgram_native (inputEvaluator i) (inputEvaluator j) .add
    (inputProgram_native i) (inputProgram_native j)) 960 (by intro args h; exact le_rfl)

@[expose] noncomputable def subNodeBudget (i j : Fin 3) :
    EvaluatorBudget (subNodeEvaluator i j) :=
  staticEvaluatorBudget _ (binaryProgram_native (inputEvaluator i) (inputEvaluator j) .sub
    (inputProgram_native i) (inputProgram_native j)) 960 (by intro args h; exact le_rfl)

@[expose] noncomputable def mulNodeBudget (i j : Fin 3) :
    EvaluatorBudget (mulNodeEvaluator i j) :=
  staticEvaluatorBudget _ (binaryProgram_native (inputEvaluator i) (inputEvaluator j) .mul
    (inputProgram_native i) (inputProgram_native j)) 960 (by intro args h; exact le_rfl)

@[expose] noncomputable def powerNodeBudget (k : ℕ) :
    EvaluatorBudget (powerNodeEvaluator k) :=
  staticEvaluatorBudget _ (fixedPowerEvaluator_native k) (5*(64+k+64))
    (by intro args h; exact le_rfl)

@[expose] noncomputable def compareNodeBudget :
    EvaluatorBudget compareNodeEvaluator :=
  staticEvaluatorBudget _ (kernelProgram_native compareKernel) 1600
    (by intro args h; exact le_rfl)

@[expose] noncomputable def selectNodeBudget :
    EvaluatorBudget selectNodeEvaluator :=
  staticEvaluatorBudget _ (kernelProgram_native selectKernel) 1600
    (by intro args h; exact le_rfl)

@[expose] noncomputable def powerTwoNodeBudget :
    EvaluatorBudget powerTwoNodeEvaluator :=
  (kernelEvaluatorBudget powerTwoKernel _ powerTwoKernel_natCap).weaken _ _
    (by intro args h;trivial) (by intro args h;simp only [Expr.cost,eval];omega)

@[expose] noncomputable def sqrtNodeBudget :
    EvaluatorBudget sqrtNodeEvaluator :=
  (kernelEvaluatorBudget ceilingSqrtKernel _ ceilingSqrtKernel_natCap).weaken _ _
    (by intro args h;exact h.2) (by intro args h;simp only [Expr.cost,eval];omega)

@[expose] noncomputable def rootNodeBudget (k : ℕ) :
    EvaluatorBudget (rootNodeEvaluator k) :=
  (kernelEvaluatorBudget (rootExponentKernel k) _ (rootExponentKernel_natCap k)).weaken _ _
    (by intro args h;exact ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩)
    (by intro args h;simp only [Expr.cost,eval];omega)

#print axioms inputNodeBudget
#print axioms literalNodeBudget
#print axioms addNodeBudget
#print axioms subNodeBudget
#print axioms mulNodeBudget
#print axioms powerNodeBudget
#print axioms compareNodeBudget
#print axioms selectNodeBudget
#print axioms powerTwoNodeBudget
#print axioms sqrtNodeBudget
#print axioms rootNodeBudget
end SchurFormal.NativeControl.Compiler
