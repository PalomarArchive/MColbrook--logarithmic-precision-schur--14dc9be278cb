module
public import Schur.MainRangeRequests
public import Schur.DescriptorTrace
public import Schur.MainHaltAssembly
public section
namespace SchurFormal.MainProof
open MainVM Operational AdaptiveHistory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

theorem main_packet_fit_of_zero_charge {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (kd kp : ℕ) (tape : FairBitTape cap)
    (steps width : ℕ) (request : RangeRequest)
    (zero : rangeRequestCharge (mainRangeRequest (execution mainProgram A kd kp tape steps))=0)
    (someRequest : mainRangeRequest (execution mainProgram A kd kp tape steps)=some request) :
    (execution mainProgram A kd kp tape steps).usedBits+
      (request.dimension*request.rank)*(width+width) ≤ cap := by
  rw [someRequest] at zero
  change request.dimension*request.rank=0 at zero
  rw [zero,Nat.zero_mul,Nat.add_zero]
  exact execution_usedBits_le_cap mainProgram A kd kp tape steps

theorem main_zero_trace_prefix_packet_fit {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (kd kp : ℕ) (tape : FairBitTape cap)
    (start steps width : ℕ)
    (zero : traceSum (fun s=>rangeRequestCharge (mainRangeRequest s)) A tape
      (execution mainProgram A kd kp tape start) steps=0)
    (i : ℕ) (hi : i<steps) (request : RangeRequest)
    (someRequest : mainRangeRequest (execution mainProgram A kd kp tape (start+i))=some request) :
    (execution mainProgram A kd kp tape (start+i)).usedBits+
      (request.dimension*request.rank)*(width+width) ≤ cap := by
  have pointwise:=traceSum_zero_at (fun s=>rangeRequestCharge (mainRangeRequest s))
    A tape (execution mainProgram A kd kp tape start) steps zero i hi
  have composition : execution mainProgram A kd kp tape (start+i)=
      runFrom mainProgram A tape (execution mainProgram A kd kp tape start) i := by
    rw [execution_eq_runFrom_initial,runFrom_add,execution_eq_runFrom_initial]
  rw [←composition] at pointwise
  exact main_packet_fit_of_zero_charge A kd kp tape (start+i) width request pointwise someRequest

end SchurFormal.MainProof
