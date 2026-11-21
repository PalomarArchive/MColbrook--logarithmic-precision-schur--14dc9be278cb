module
public import Schur.MainAllPathsRun
public import Schur.MainExecutionTrace
public import Schur.MainTraceSuccessProbability
public section
namespace SchurFormal.MainProof
open MainVM Operational ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

theorem main_encoded_guarantees:EncodedMainGuarantees mainProgram mainWorkCap mainWordCap:=by
  constructor
  · intro n kd kp cap hv hcap A _ tape
    exact main_run_within_bounds A tape kd kp hv hcap
  · intro n kd kp cap hv hcap A hA
    apply main_success_probability_of_execution_trace A kd kp hv hA
      ((main_work_cap_tape_room n kd kp).trans hcap)
    · intro tape
      obtain ⟨base,halt⟩:=(main_run_within_bounds A tape kd kp hv hcap).1
      exact ⟨cap,le_rfl,base,halt⟩
    · intro tape i q request
      exact (main_execution_trace_bounds A tape kd kp hv hcap).1 i q request
    · intro tape
      exact (main_execution_trace_bounds A tape kd kp hv hcap).2

end SchurFormal.MainProof
