module
public import Schur.MainFailureEvents
public import Schur.MainSuccessBudget
public section
namespace SchurFormal.MainProof
open MainVM ExplicitSchedule ControlGrowth AdaptiveHistory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 65536

theorem main_probability_of_trace_and_correctness {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (kd kp:ℕ) (hv:Valid n kd kp) (hA:spectralNorm A≤1)
    (room:mainInitialBits n kd kp+2*(requestParameters n kd kp).mG≤cap)
    (fit:∀(tape:FairBitTape cap) (i:Fin cap) q,
      mainRangeRequest (execution mainProgram A kd kp tape i.val)=some q →
      (execution mainProgram A kd kp tape i.val).usedBits+
        (q.dimension*q.rank)*((requestParameters n kd kp).mU+(requestParameters n kd kp).mU)≤cap)
    (charge:∀tape:FairBitTape cap,
      (∑i:Fin cap,rangeRequestCharge
        (mainRangeRequest (execution mainProgram A kd kp tape i.val)))≤n^3-n^2)
    (correct:∀tape:FairBitTape cap,¬mainInitialBad A kd kp tape → ¬mainGridBad A kd kp tape →
      ¬mainRangeBad A kd kp cap tape → GoodOutput mainProgram A kd kp cap (dyadicValue kd) tape):
    successProbability mainProgram A kd kp cap (dyadicValue kd)≥1-dyadicValue kp:=by
  have hp:0<dyadicValue kp:=by unfold dyadicValue;positivity
  have encoding:RequestEncoding (dyadicValue kp) kp:=⟨by linarith,le_rfl⟩
  exact requested_success_probability_of_failure_events mainProgram A kd kp hv
    (dyadicValue kd) (dyadicValue kp) hp encoding
    (mainInitialBad A kd kp) (mainGridBad A kd kp) (mainRangeBad A kd kp cap) correct
    (main_initial_bad_probability A kd kp hv hA room)
    (main_grid_bad_probability A kd kp hv room)
    (requested_main_range_failure_probability A kd kp cap hv fit charge)

end SchurFormal.MainProof
