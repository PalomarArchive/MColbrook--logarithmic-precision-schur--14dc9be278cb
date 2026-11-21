module
public import Schur.MainGlobalGatedPackets
public section
namespace SchurFormal.MainProof
open MainVM Operational SubdivisionValue ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

theorem main_source_correct_of_failure_events {cap n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (kd kp : ℕ) (hv : Valid n kd kp)
    (hA : spectralNorm A ≤ 1) (tape : FairBitTape cap)
    (limit haltSteps haltBase : ℕ)
    (halt : (execution mainProgram A kd kp tape haltSteps).status=.halted haltBase)
    (haltLimit : haltSteps ≤ limit)
    (room : 2*(requestParameters n kd kp).mU*n^3+2*(requestParameters n kd kp).mG ≤ cap)
    (initialGood : ¬mainInitialBad A kd kp tape) (gridGood : ¬mainGridBad A kd kp tape)
    (rangeGood : ¬mainRangeBad A kd kp limit tape) :
    ∃final : State n,
      runSubdivision tape (requestedSubdivisionControls n kd kp (requestedPrecision n kd kp))
        (requestParameters n kd kp).D (mainInitialMatrix A kd kp tape)
        (mainInitialAlpha tape n kd kp) (mainInitialBeta tape n kd kp)
        (mainInitialBits n kd kp+2*(requestParameters n kd kp).mG) (n*n)=some final ∧
      (∀i j : Fin n, j.val < i.val → final.S i j=0) ∧
      spectralNorm (A-final.Q*final.S*final.Q.conjTranspose)<(requestParameters n kd kp).delta ∧
      spectralNorm (final.Q.conjTranspose*final.Q-1)<(requestParameters n kd kp).delta := by
  have packets := main_no_range_bad_gated_packets A kd kp hv hA tape limit haltSteps haltBase
    halt haltLimit room initialGood rangeGood
  exact main_source_correct_of_gated_packets A kd kp hv hA tape initialGood gridGood packets

end SchurFormal.MainProof
