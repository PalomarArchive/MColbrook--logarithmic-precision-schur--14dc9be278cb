module
public import Schur.MainEventGoodOutput
public import Schur.MainProbabilityAssembly
public section
namespace SchurFormal.MainProof
open MainVM ExplicitSchedule ControlGrowth AdaptiveHistory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

/-- Numerical correctness and the complete requested failure budget, with only
the separately proved operational halt, packet-fit and charge ledger remaining. -/
theorem main_success_probability_of_execution_trace {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (kd kp : ℕ) (hv : Valid n kd kp)
    (hA : spectralNorm A ≤ 1)
    (room : 2*(requestParameters n kd kp).mU*n^3+2*(requestParameters n kd kp).mG ≤ cap)
    (halts : ∀tape : FairBitTape cap, ∃steps≤cap, ∃base,
      (execution mainProgram A kd kp tape steps).status=.halted base)
    (fit : ∀(tape : FairBitTape cap) (i : Fin cap) q,
      mainRangeRequest (execution mainProgram A kd kp tape i.val)=some q →
      (execution mainProgram A kd kp tape i.val).usedBits+
        (q.dimension*q.rank)*((requestParameters n kd kp).mU+
          (requestParameters n kd kp).mU) ≤ cap)
    (charge : ∀tape : FairBitTape cap,
      (∑i : Fin cap, rangeRequestCharge
        (mainRangeRequest (execution mainProgram A kd kp tape i.val))) ≤ n^3-n^2) :
    successProbability mainProgram A kd kp cap (dyadicValue kd) ≥ 1-dyadicValue kp := by
  have initFit : mainInitialBits n kd kp+2*(requestParameters n kd kp).mG ≤ cap := by
    have powers : n*n ≤ n^3 := by
      simpa only [pow_two] using Nat.pow_le_pow_right hv.1 (show 2 ≤ 3 by decide)
    have count : mainInitialBits n kd kp=2*(requestParameters n kd kp).mU*(n*n) := rfl
    rw [count]
    exact (Nat.add_le_add_right
      (Nat.mul_le_mul_left (2*(requestParameters n kd kp).mU) powers) _).trans room
  apply main_probability_of_trace_and_correctness A kd kp hv hA initFit fit charge
  intro tape initialGood gridGood rangeGood
  obtain ⟨steps,hSteps,base,halt⟩ := halts tape
  exact main_good_output_of_failure_events A kd kp hv hA tape steps base halt hSteps
    room initialGood gridGood rangeGood

end SchurFormal.MainProof
