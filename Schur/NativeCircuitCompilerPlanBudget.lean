module
public import Schur.NativeCircuitCompilerPlanBuild
public import Schur.NativeNodeBudgets
public import Schur.NativeTableBudget
public section
namespace SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

structure EvaluatorContract {v : (Fin 3 → ℕ) → ℕ} {s : (Fin 3 → ℕ) → Prop}
    {c : (Fin 3 → ℕ) → ℕ} (ev : Evaluator v s c) where
  budget : EvaluatorBudget ev
  native : ∀pc,NativeOnly (ev.program.code pc)

@[expose] def CircuitPlan.Contracts {B next nodes} (plan : CircuitPlan B next nodes) : Type :=
  match plan with
  | .nil _ => PUnit
  | .cons next node nodes hnext hlower hsources ev rest =>
    EvaluatorContract ev × rest.Contracts

@[expose] noncomputable def CircuitPlan.budget {B next nodes} (hB : 3 ≤ B)
    (plan : CircuitPlan B next nodes) :
    plan.Contracts → TableEvaluatorBudget (plan.compile hB) :=
  match plan with
  | .nil _ => fun _=>tableIdentityBudget B hB
  | .cons next node nodes hnext hlower hsources ev rest =>
    fun cert=>sequenceEvaluatorBudget (f := CircuitPlan.step node next hnext hsources)
      (g := rest.transform) hB
      (nodeTableEvaluator B hB ev (fun i=>⟨node.sources i,hsources i⟩) ⟨next,hnext⟩ hlower)
      (rest.compile hB)
      (nodeTableBudget B hB ev (fun i=>⟨node.sources i,hsources i⟩) ⟨next,hnext⟩ hlower
        cert.1.budget cert.1.native)
      (rest.budget hB cert.2)

@[expose] noncomputable def CircuitPlan.contractsOfProviders
    (B next : ℕ) (nodes : List CircuitNode)
    (hlower : 3 ≤ next) (hfit : next+nodes.length ≤ B)
    (hbefore : CircuitBefore next nodes)
    (providers : ∀node∈nodes,NodeEvaluator node.formula)
    (contracts : ∀node hmem,EvaluatorContract (providers node hmem)) :
    (CircuitPlan.ofProviders B next nodes hlower hfit hbefore providers).Contracts :=
  match nodes with
  | [] => PUnit.unit
  | node::nodes =>
    ⟨contracts node (by simp),
      CircuitPlan.contractsOfProviders B (next+1) nodes (by omega)
        (by simp only [List.length_cons] at hfit;omega) hbefore.2
        (fun q hq=>providers q (by simp [hq]))
        (fun q hq=>contracts q (by simp [hq]))⟩

@[expose] noncomputable def inputNodeContract (i : Fin 3) :
    EvaluatorContract (inputNodeEvaluator i) := ⟨inputNodeBudget i,inputProgram_native i⟩
@[expose] noncomputable def literalNodeContract (k : ℕ) :
    EvaluatorContract (literalNodeEvaluator k) := ⟨literalNodeBudget k,literalProgram_native k⟩
@[expose] noncomputable def addNodeContract (i j : Fin 3) :
    EvaluatorContract (addNodeEvaluator i j) :=
  ⟨addNodeBudget i j,binaryProgram_native (inputEvaluator i) (inputEvaluator j) .add
    (inputProgram_native i) (inputProgram_native j)⟩
@[expose] noncomputable def subNodeContract (i j : Fin 3) :
    EvaluatorContract (subNodeEvaluator i j) :=
  ⟨subNodeBudget i j,binaryProgram_native (inputEvaluator i) (inputEvaluator j) .sub
    (inputProgram_native i) (inputProgram_native j)⟩
@[expose] noncomputable def mulNodeContract (i j : Fin 3) :
    EvaluatorContract (mulNodeEvaluator i j) :=
  ⟨mulNodeBudget i j,binaryProgram_native (inputEvaluator i) (inputEvaluator j) .mul
    (inputProgram_native i) (inputProgram_native j)⟩
@[expose] noncomputable def powerNodeContract (k : ℕ) :
    EvaluatorContract (powerNodeEvaluator k) := ⟨powerNodeBudget k,fixedPowerEvaluator_native k⟩
@[expose] noncomputable def compareNodeContract :
    EvaluatorContract compareNodeEvaluator := ⟨compareNodeBudget,kernelProgram_native compareKernel⟩
@[expose] noncomputable def selectNodeContract :
    EvaluatorContract selectNodeEvaluator := ⟨selectNodeBudget,kernelProgram_native selectKernel⟩
@[expose] noncomputable def powerTwoNodeContract :
    EvaluatorContract powerTwoNodeEvaluator := ⟨powerTwoNodeBudget,kernelProgram_native powerTwoKernel⟩
@[expose] noncomputable def sqrtNodeContract :
    EvaluatorContract sqrtNodeEvaluator := ⟨sqrtNodeBudget,kernelProgram_native ceilingSqrtKernel⟩
@[expose] noncomputable def rootNodeContract (k : ℕ) :
    EvaluatorContract (rootNodeEvaluator k) := ⟨rootNodeBudget k,kernelProgram_native (rootExponentKernel k)⟩

#print axioms CircuitPlan.budget
#print axioms CircuitPlan.contractsOfProviders
#print axioms inputNodeContract
#print axioms literalNodeContract
#print axioms addNodeContract
#print axioms subNodeContract
#print axioms mulNodeContract
#print axioms powerNodeContract
#print axioms compareNodeContract
#print axioms selectNodeContract
#print axioms powerTwoNodeContract
#print axioms sqrtNodeContract
#print axioms rootNodeContract
end SchurFormal.NativeControl.Compiler
