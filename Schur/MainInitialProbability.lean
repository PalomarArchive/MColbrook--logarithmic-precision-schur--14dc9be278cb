module
public import Schur.MainInitialWitness
public import Schur.FreshPacketGlobal
public import Schur.FullCapFreshPackets
public section
namespace SchurFormal.MainProof
open ExplicitSchedule ControlGrowth Gaussian PrecisionSchedule RandomWordVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

theorem prefix_failure_probability {cap count:ℕ} (E:FairBitTape count→Prop) (q:ℝ)
    (hfit:count≤cap) (hE:uniformFiniteProbability E≤q):
    uniformFiniteProbability (fun tape:FairBitTape cap=>E (segmentTape tape 0 count))≤q:=by
  obtain ⟨extra,hExtra⟩:=Nat.exists_eq_add_of_le hfit
  have he:cap=0+(count+extra):=by omega
  clear hExtra
  subst cap
  have hh:=freshPacket_global_failure_probability 0 count extra (fun _ packet=>E packet) q (fun _=>hE)
  simpa only [freshPacketFactor_segment] using hh

theorem requested_initial_failure_probability (n kd kp b:ℕ) (hv:Valid n kd kp)
    (hb:requestedPrecision n kd kp≤b) (A:Matrix (Fin n) (Fin n) ℂ) (hA:spectralNorm A≤1):
    let p:=requestParameters n kd kp
    uniformFiniteProbability (fun bits=>¬InitialSampleWitness n b p.J p.ell p.mU A p.gamma p.zeta p.t p.r bits)≤
      5*p.beta+6*(n:ℝ)^2*dyadicValue p.ell:=by
  let p:=requestParameters n kd kp
  have dom:=valid_parameters_domain n kd kp hv
  have minima:MinimumBudgets p:=parameters_minimumBudgets n _ _ _
  have gamma1:p.gamma≤1:=
    (amplitude_domain n hv.1 (dyadicValue kd) (dyadicValue kp)
      (by unfold dyadicValue;positivity) (dyadicValue_lt_half kd hv.2.1)).2
  have beta0:0<p.beta:=beta_positive n kd kp
  have beta1:p.beta≤1:=by
    have hh:=dyadicValue_le_one kp
    change dyadicValue kp/8≤1
    linarith
  have ell19:19≤p.ell:=le_max_left _ _
  have hAmplitude:p.gamma*((n:ℝ)*(Nat.ceil (Real.sqrt (p.ell:ℝ)):ℝ))≤1:=by
    change p.gamma*p.VG≤1
    have hbudget:=(confidenceAmplitude_budget p.delta p.VG dom.tolerance_positive dom.gaussian_positive).2
    have hd:p.delta≤1:=dyadicValue_le_one kd
    change p.gamma*p.VG≤p.delta/16 at hbudget
    linarith
  have mesh:1/((2^p.mU:ℕ):ℝ)≤p.zeta*dyadicValue p.ell^2/64:=by
    change 1/((2^(samplerUniformCount p.ell p.zeta):ℕ):ℝ)≤_
    simpa only [dyadicValue,zpow_neg,zpow_natCast,one_div,Nat.cast_pow,Nat.cast_ofNat] using
      samplerUniformCount_mesh p.ell p.zeta dom.sampling_positive
  have prec:roundingUnit b≤p.zeta*dyadicValue p.ell/
      ((2:ℝ)^60*((p.ell:ℝ)+1)^2*((samplerSeriesCount p.ell p.zeta:ℝ)+1)^2):=
    directPrecision_sampler p.toData dom b hb
  exact finite_initial_sample_failure n hv.1 A hA p.gamma p.beta (gamma_positive n kd kp hv) gamma1
    beta0 beta1 b ((requestedPrecision_ge_two n kd kp).trans hb) p.ell ell19 p.zeta
    dom.sampling_positive minima.sampling_quarter p.mU hAmplitude mesh prec

theorem requested_full_initial_failure_probability {cap n:ℕ}
    (kd kp b:ℕ) (hv:Valid n kd kp) (hb:requestedPrecision n kd kp≤b)
    (A:Matrix (Fin n) (Fin n) ℂ) (hA:spectralNorm A≤1)
    (hfit:(n*n)*((requestParameters n kd kp).mU+(requestParameters n kd kp).mU)≤cap):
    let p:=requestParameters n kd kp
    uniformFiniteProbability (fun tape:FairBitTape cap=>¬InitialSampleWitness n b p.J p.ell p.mU A
      p.gamma p.zeta p.t p.r (segmentTape tape 0 ((n*n)*(p.mU+p.mU))))≤
      5*p.beta+6*(n:ℝ)^2*dyadicValue p.ell:=
  prefix_failure_probability _ _ hfit (requested_initial_failure_probability n kd kp b hv hb A hA)

end SchurFormal.MainProof
