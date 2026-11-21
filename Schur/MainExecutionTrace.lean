module
public import Schur.MainExecutionTraceComposition
public import Schur.MainSubdivisionTrace
public section
namespace SchurFormal.MainProof
open MainVM Operational ExplicitSchedule ControlGrowth AdaptiveHistory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536

theorem main_execution_trace_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap) (kd kp:ℕ) (hv:Valid n kd kp)
    (hcap:mainWorkCap n kd kp≤cap):
    (∀(i:Fin cap) q,mainRangeRequest (execution mainProgram A kd kp tape i.val)=some q →
      (execution mainProgram A kd kp tape i.val).usedBits+
        (q.dimension*q.rank)*((requestParameters n kd kp).mU+(requestParameters n kd kp).mU)≤cap) ∧
    (∑i:Fin cap,rangeRequestCharge (mainRangeRequest (execution mainProgram A kd kp tape i.val)))≤n^3-n^2:=by
  apply main_execution_trace_of_subdivision A tape kd kp hv hcap
  intro s ready i0 native
  obtain ⟨steps,bound,returned,_,_,_,fits,charge⟩:=main_subdivision_all_paths_traced tape A s kd kp hv ready i0 native
    ((main_work_cap_tape_room n kd kp).trans hcap)
  exact ⟨steps,bound,returned,fits,by simpa only [pow_two] using charge⟩

end SchurFormal.MainProof
