module
public import Schur.MainSourcePrefixEntry
public import Schur.MainSourceCorrectness
public section
namespace SchurFormal.MainProof
open MainVM Operational SubdivisionValue BFSPhysical BFSLevelVM BFSRepeatVM ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

/-- Every gated source request is a literal execution request. The source
prefix may be considered before its next packet succeeds. -/
theorem main_no_range_bad_gated_packets {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (kd kp : ℕ) (hv : Valid n kd kp)
    (hA : spectralNorm A ≤ 1) (tape : FairBitTape cap)
    (limit haltSteps haltBase : ℕ)
    (halt : (execution mainProgram A kd kp tape haltSteps).status=.halted haltBase)
    (haltLimit : haltSteps ≤ limit)
    (room : 2*(requestParameters n kd kp).mU*n^3+2*(requestParameters n kd kp).mG ≤ cap)
    (initialGood : ¬mainInitialBad A kd kp tape) (rangeGood : ¬mainRangeBad A kd kp limit tape) :
    GoodInvariantGatedPackets tape
      (requestedSubdivisionControls n kd kp (requestedPrecision n kd kp))
      (requestParameters n kd kp).D (mainSourceInitial A kd kp tape)
      (mainSourceInvariant A kd kp tape) (requestParameters n kd kp).zeta (requestParameters n kd kp).s := by
  let params := requestParameters n kd kp
  let b := requestedPrecision n kd kp
  let c := requestedSubdivisionControls n kd kp b
  let bits := RandomWordVM.segmentTape tape 0 ((n*n)*(params.mU+params.mU))
  let Ghat := initialSampleMatrix n b params.J params.ell params.mU bits
  let M0 := formationInput b params.gamma A Ghat
  have initFit : mainInitialBits n kd kp+2*params.mG ≤ cap := by
    have powers : n*n ≤ n^3 := by
      simpa only [pow_two] using Nat.pow_le_pow_right hv.1 (show 2 ≤ 3 by decide)
    have count : mainInitialBits n kd kp=2*params.mU*(n*n) := rfl
    rw [count]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left (2*params.mU) powers) _).trans room
  obtain ⟨cert,_,T₀,_,ready,_,_,_⟩ := main_good_initial_entry A kd kp hv hA tape initFit initialGood
  let s₀ := runFrom mainProgram A tape (SchurFormal.initialState mainProgram n kd kp) T₀
  have actualReady : MainReadyToSubdivide tape A Ghat s₀ kd kp := ready
  have initialEq : mainSourceInitial A kd kp tape=mainSourceInitialState tape M0 kd kp := rfl
  rw [initialEq]
  intro j value path before _ nonscalar
  obtain ⟨T₁,_,pc,status,rep,_⟩ := main_source_prefix_entry tape A Ghat s₀ kd kp hv actualReady
    room j value path before nonscalar
  let entry := runFrom mainProgram A tape s₀ T₁
  let d := mainRepeatData n c.magnitude j
  have atState : entry=execution mainProgram A kd kp tape (T₀+T₁) := by
    rw [execution_eq_runFrom_initial,Operational.runFrom_add]
  have counter := main_source_initial_counter tape M0 kd kp hv
  have counts := LevelPrefix_counters path (2*params.mG) counter
  have rounding := main_source_prefix_rounded_midpoints tape M0 kd kp hv j value path before
  exact main_gated_packets_at_level_entry A kd kp tape entry (T₀+T₁) limit haltSteps haltBase
    atState halt haltLimit rangeGood c rfl d (levelHorizontal j) value (2*params.mG)
    (main_sweep_static_layout n c.magnitude _ _)
    (main_sweep_initialization_layout n c.magnitude _ _)
    (main_requested_sweep_numerics n kd kp b hv le_rfl) pc rep counts.2 counts.1 room rounding

end SchurFormal.MainProof
