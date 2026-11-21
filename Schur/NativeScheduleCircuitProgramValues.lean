module
public import Schur.NativeScheduleCircuitProgram
public section
namespace SchurFormal.NativeSchedule.Circuit
open NativeControl NativeControl.Compiler ControlGrowth Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 40000
set_option maxHeartbeats 4000000

theorem initialTable_extend (n kd kp : ℕ) :
    extendTable (initialTable n kd kp)=inputValues (inputData n kd kp) := by
  funext r
  by_cases hr:r<441
  · simp only [extendTable,hr,initialTable,dite_eq_left]
  · have hr3 : ¬r<3 := by omega
    simp [extendTable,hr,inputValues,hr3]

theorem parameter_transform_values (n kd kp : ℕ) (i : Fin 441) :
    parameterPlan.transform (initialTable n kd kp) i=
      eval (inputData n kd kp) (table i.val) := by
  have h:=congrFun (parameterPlan.transform_spec (initialTable n kd kp)) i.val
  rw [initialTable_extend] at h
  simp only [extendTable,i.isLt,dite_eq_left] at h
  change parameterPlan.transform (initialTable n kd kp) i=
    evaluateCircuit (inputValues (inputData n kd kp)) 3
      (nodes.map AnnotatedNode.toCircuitNode) i.val at h
  exact h.trans (circuit_values _ i.val i.isLt)

theorem parameter_evaluate_reference (n kd kp : ℕ) (hv : Valid n kd kp)
    {m cap : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (tape : Fin cap→Bool)
    (u : MachineState parameterEvaluator.program)
    (hpc : u.pc=0) (hs : u.status=.running)
    (hvalues : ∀i,u.naturals
      (tableRegister parameterEvaluator.program 441 parameterEvaluator.tableFits i)=
        initialTable n kd kp i) :
    ∃steps,steps≤parameterPlan.cost (initialTable n kd kp) ∧
      TableResult 441 parameterEvaluator.tableFits parameterEvaluator.returnPC u
        (runFrom parameterEvaluator.program A tape u steps)
        (fun i=>eval (inputData n kd kp) (table i.val)) := by
  obtain ⟨steps,hsteps,hresult⟩:=parameter_evaluate n kd kp hv A tape u hpc hs hvalues
  refine ⟨steps,hsteps,hresult.pc,hresult.status,?_,hresult.frame⟩
  intro i
  exact (hresult.values i).trans (parameter_transform_values n kd kp i)

theorem initialTable_initialState (P : Program) (hfit : 441≤P.extraNaturals+3)
    (n kd kp : ℕ) (i : Fin 441) :
    (SchurFormal.initialState P n kd kp).naturals (tableRegister P 441 hfit i)=
      initialTable n kd kp i := by
  by_cases h0:i.val=0
  · simp [SchurFormal.initialState,tableRegister,initialTable,inputValues,inputData,h0]
  by_cases h1:i.val=1
  · simp [SchurFormal.initialState,tableRegister,initialTable,inputValues,inputData,h0,h1]
  by_cases h2:i.val=2
  · simp [SchurFormal.initialState,tableRegister,initialTable,inputValues,inputData,h0,h1,h2]
  have hi : ¬i.val<3 := by omega
  simp [SchurFormal.initialState,tableRegister,initialTable,inputValues,hi,h0,h1,h2]

theorem parameter_from_initialState (n kd kp : ℕ) (hv : Valid n kd kp)
    {m cap : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (tape : Fin cap→Bool) :
    ∃steps,steps≤parameterPlan.cost (initialTable n kd kp) ∧
      TableResult 441 parameterEvaluator.tableFits parameterEvaluator.returnPC
        (SchurFormal.initialState parameterEvaluator.program n kd kp)
        (runFrom parameterEvaluator.program A tape
          (SchurFormal.initialState parameterEvaluator.program n kd kp) steps)
        (fun i=>eval (inputData n kd kp) (table i.val)) :=
  parameter_evaluate_reference n kd kp hv A tape _ rfl rfl
    (initialTable_initialState parameterEvaluator.program parameterEvaluator.tableFits n kd kp)

end SchurFormal.NativeSchedule.Circuit
