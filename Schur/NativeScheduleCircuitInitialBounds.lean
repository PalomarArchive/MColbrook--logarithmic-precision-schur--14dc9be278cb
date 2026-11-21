module
public import Schur.NativePlanGrowthContracts
public import Schur.NativeScheduleCircuitProgramValues
public section
namespace SchurFormal.NativeSchedule.Circuit
open NativeControl NativeControl.Compiler ControlGrowth
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

@[expose] def parameterInitialBound (n kd kp:ℕ) : ℕ := n+kd+kp+2

theorem parameterInitialBound_table (n kd kp:ℕ) :
    ∀i,initialTable n kd kp i ≤ parameterInitialBound n kd kp := by
  have hInput:∀i:Fin 3,inputData n kd kp i ≤ parameterInitialBound n kd kp := by
    intro i
    fin_cases i <;> simp [inputData,parameterInitialBound] <;> omega
  intro i
  unfold initialTable inputValues
  split_ifs
  · exact hInput _
  · omega

theorem parameterInitialBound_exponential : NatExponentialBound parameterInitialBound := by
  have hkd:LinearBound (fun _ kd _=>kd) := by
    refine ⟨1,fun n kd kp hv=>?_⟩
    simpa only [one_mul] using (exponent_le_inputScale n kd kp).1
  have hkp:LinearBound (fun _ _ kp=>kp) := by
    refine ⟨1,fun n kd kp hv=>?_⟩
    simpa only [one_mul] using (exponent_le_inputScale n kd kp).2
  exact natExponential_add
    (natExponential_add (natExponential_add exponential_dimension
      (exponential_of_linear hkd)) (exponential_of_linear hkp)) (natExponential_const 2)

#print axioms parameterInitialBound_table
#print axioms parameterInitialBound_exponential
end SchurFormal.NativeSchedule.Circuit
