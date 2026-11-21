module
public import Schur.MainRangeRequests
public import Schur.MainInitialProbability
public section
namespace SchurFormal.MainProof
open MainVM Operational AdaptiveHistory ExplicitSchedule ControlGrowth Gaussian PrecisionSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536

theorem requested_sampler_probability_rows (n kd kp b:ℕ) (hv:Valid n kd kp)
    (hb:requestedPrecision n kd kp≤b):
    let p:=requestParameters n kd kp
    2≤b ∧ 19≤p.ell ∧ 0<p.zeta ∧ p.zeta≤1/4 ∧
      1/((2^p.mU:ℕ):ℝ)≤p.zeta*dyadicValue p.ell^2/64 ∧
      roundingUnit b≤p.zeta*dyadicValue p.ell/
        ((2:ℝ)^60*((p.ell:ℝ)+1)^2*((samplerSeriesCount p.ell p.zeta:ℝ)+1)^2):=by
  let p:=requestParameters n kd kp
  have dom:=valid_parameters_domain n kd kp hv
  have minima:MinimumBudgets p:=parameters_minimumBudgets n _ _ _
  refine ⟨(requestedPrecision_ge_two n kd kp).trans hb,le_max_left _ _,
    dom.sampling_positive,minima.sampling_quarter,?_,directPrecision_sampler p.toData dom b hb⟩
  change 1/((2^(samplerUniformCount p.ell p.zeta):ℕ):ℝ)≤_
  simpa only [dyadicValue,zpow_neg,zpow_natCast,one_div,Nat.cast_pow,Nat.cast_ofNat] using
    samplerUniformCount_mesh p.ell p.zeta dom.sampling_positive

theorem requested_main_range_failure_probability {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (kd kp limit:ℕ) (hv:Valid n kd kp)
    (hfit:∀(tape:FairBitTape cap) (i:Fin limit) q,
      mainRangeRequest (execution mainProgram A kd kp tape i.val)=some q →
      (execution mainProgram A kd kp tape i.val).usedBits+
        (q.dimension*q.rank)*((requestParameters n kd kp).mU+(requestParameters n kd kp).mU)≤cap)
    (hcost:∀tape:FairBitTape cap,
      (∑i:Fin limit,rangeRequestCharge
        (mainRangeRequest (execution mainProgram A kd kp tape i.val)))≤n^3-n^2):
    let p:=requestParameters n kd kp
    uniformFiniteProbability (fun tape:FairBitTape cap=>∃i:Fin limit,
      rangeRequestFailure (requestedPrecision n kd kp) p.ell p.mU p.zeta p.s
        (execution mainProgram A kd kp tape i.val).usedBits
        (mainRangeRequest (execution mainProgram A kd kp tape i.val)) tape)≤
      (6*dyadicValue p.ell+p.s^2)*((n^3-n^2:ℕ):ℝ):=by
  let p:=requestParameters n kd kp
  have rows:=requested_sampler_probability_rows n kd kp (requestedPrecision n kd kp) hv le_rfl
  have theta0:0<p.s:=(requested_split_parameter_bounds n kd kp hv).2.2.2.2
  exact execution_range_requests_failure_probability mainProgram A kd kp limit mainRangeRequest
    p.s theta0 (requestedPrecision n kd kp) rows.1 p.ell rows.2.1 p.zeta rows.2.2.1
    rows.2.2.2.1 p.mU (n^3-n^2) hfit hcost rows.2.2.2.2.1 rows.2.2.2.2.2

theorem no_main_range_failure_at {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ)
    (kd kp limit:ℕ) (tape:FairBitTape cap)
    (good:¬∃i:Fin limit,rangeRequestFailure (requestedPrecision n kd kp)
      (requestParameters n kd kp).ell (requestParameters n kd kp).mU
      (requestParameters n kd kp).zeta (requestParameters n kd kp).s
      (execution mainProgram A kd kp tape i.val).usedBits
      (mainRangeRequest (execution mainProgram A kd kp tape i.val)) tape)
    (i:ℕ) (hi:i<limit):
    ¬rangeRequestFailure (requestedPrecision n kd kp)
      (requestParameters n kd kp).ell (requestParameters n kd kp).mU
      (requestParameters n kd kp).zeta (requestParameters n kd kp).s
      (execution mainProgram A kd kp tape i).usedBits
      (mainRangeRequest (execution mainProgram A kd kp tape i)) tape:=by
  intro bad
  exact good ⟨⟨i,hi⟩,bad⟩

end SchurFormal.MainProof
