module
public import Schur.NativeExpressionCompilerChoice
public import Schur.NativeExpressionCompilerFixedPower
public import Schur.NativeExpressionSpecification

public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

abbrev NodeEvaluator (e : Expr) :=
  Evaluator (fun args => eval args e) (fun args => Expr.Safe args e) (fun args => 5 * Expr.cost args e)

@[expose] noncomputable def inputNodeEvaluator (i : Fin 3) : NodeEvaluator (.input i) :=
  (inputEvaluator i).weaken _ _ (by intro args h; trivial) (by intro args h; norm_num [Expr.cost])

@[expose] noncomputable def literalNodeEvaluator (k : ℕ) : NodeEvaluator (.literal k) :=
  (literalEvaluator k).weaken _ _ (by intro args h; trivial) (by intro args h; norm_num [Expr.cost])

@[expose] noncomputable def addNodeEvaluator (i j : Fin 3) : NodeEvaluator (.add (.input i) (.input j)) :=
  (binaryEvaluator (inputEvaluator i) (inputEvaluator j) .add (by decide) (by decide)).weaken _ _
    (by intro args h; exact ⟨trivial, trivial⟩) (by intro args h; norm_num [Expr.cost])

@[expose] noncomputable def subNodeEvaluator (i j : Fin 3) : NodeEvaluator (.sub (.input i) (.input j)) :=
  (binaryEvaluator (inputEvaluator i) (inputEvaluator j) .sub (by decide) (by decide)).weaken _ _
    (by intro args h; exact ⟨trivial, trivial⟩) (by intro args h; norm_num [Expr.cost])

@[expose] noncomputable def mulNodeEvaluator (i j : Fin 3) : NodeEvaluator (.mul (.input i) (.input j)) :=
  (binaryEvaluator (inputEvaluator i) (inputEvaluator j) .mul (by decide) (by decide)).weaken _ _
    (by intro args h; exact ⟨trivial, trivial⟩) (by intro args h; norm_num [Expr.cost])

@[expose] noncomputable def powerTwoNodeEvaluator : NodeEvaluator (.powerTwo (.input 0)) :=
  (kernelEvaluator powerTwoKernel).weaken _ _
    (by intro args h; trivial) (by intro args h; simp only [Expr.cost, eval]; omega)

@[expose] noncomputable def sqrtNodeEvaluator : NodeEvaluator (.ceilingSquareRoot (.input 0)) :=
  (kernelEvaluator ceilingSqrtKernel).weaken _ _
    (by intro args h; exact h.2) (by intro args h; simp only [Expr.cost, eval]; omega)

@[expose] noncomputable def rootNodeEvaluator (k : ℕ) :
    NodeEvaluator (.rootExponent k (.input 0) (.input 1)) :=
  (kernelEvaluator (rootExponentKernel k)).weaken _ _
    (by intro args h; exact ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩)
    (by intro args h; simp only [Expr.cost, eval]; omega)

@[expose] noncomputable def powerNodeEvaluator (k : ℕ) :
    NodeEvaluator (.power k (.input 0)) :=
  (fixedPowerEvaluator k).weaken _ _
    (by intro args h; trivial) (by intro args h; simp only [Expr.cost]; omega)

@[expose] noncomputable def compareNodeEvaluator :
    NodeEvaluator (.chooseLE (.input 0) (.input 1) (.literal 1) (.literal 0)) :=
  (kernelEvaluator compareKernel).weaken _ _
    (by intro args h; trivial) (by intro args h; norm_num [Expr.cost])

@[expose] noncomputable def selectNodeEvaluator :
    NodeEvaluator (.chooseLE (.literal 1) (.input 0) (.input 1) (.input 2)) :=
  ((kernelEvaluator selectKernel).revalue
    (w := fun args => eval args (.chooseLE (.literal 1) (.input 0) (.input 1) (.input 2)))
    (by
      intro args
      simp only [eval]
      split_ifs <;> omega)).weaken _ _
    (by intro args h; trivial) (by intro args h; norm_num [Expr.cost])

#print axioms inputNodeEvaluator
#print axioms literalNodeEvaluator
#print axioms addNodeEvaluator
#print axioms subNodeEvaluator
#print axioms mulNodeEvaluator
#print axioms powerTwoNodeEvaluator
#print axioms sqrtNodeEvaluator
#print axioms rootNodeEvaluator
#print axioms powerNodeEvaluator
#print axioms compareNodeEvaluator
#print axioms selectNodeEvaluator
end SchurFormal.NativeControl.Compiler
