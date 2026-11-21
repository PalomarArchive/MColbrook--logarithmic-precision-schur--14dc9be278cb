module
public import Schur.ScheduleMiddleGrowth
public section
namespace SchurFormal.ControlGrowth
open SchurFormal.ExplicitSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem envelope_nat_add_one {f : ℕ → ℕ → ℕ → ℕ} (hf : LinearBound f) :
    Envelope (fun n kd kp => (f n kd kp : ℝ)+1) := by
  simpa only [Nat.cast_add,Nat.cast_one] using
    envelope_of_linear (linear_add hf (linear_const 1))

theorem endpoint_envelope :
    Envelope (fun n kd kp => dyadicValue (requestParameters n kd kp).ell) :=
  envelope_dyadic_of_linear confidenceEll_linear

theorem samplerWord_linear :
    LinearBound (fun n kd kp => (requestParameters n kd kp).mU) :=
  linear_log2ceil
    (envelope_div (envelope_const 64)
      (envelope_mul entryError_envelope (envelope_pow endpoint_envelope 2))).1 (by
        intro n kd kp hv
        have hz := (valid_parameters_domain n kd kp hv).sampling_positive
        have ha : 0 < dyadicValue (requestParameters n kd kp).ell := by
          unfold dyadicValue
          positivity
        positivity)

theorem samplerSeries_linear :
    LinearBound (fun n kd kp => (requestParameters n kd kp).J) :=
  linear_add (linear_const 32)
    (linear_log2ceil
      (envelope_div
        (envelope_mul (envelope_const ((2 : ℝ)^16)) (envelope_nat_add_one confidenceEll_linear))
        (envelope_mul entryError_envelope endpoint_envelope)).1 (by
          intro n kd kp hv
          have hz := (valid_parameters_domain n kd kp hv).sampling_positive
          have ha : 0 < dyadicValue (requestParameters n kd kp).ell := by
            unfold dyadicValue
            positivity
          positivity))

theorem signBound_envelope :
    Envelope (fun n kd kp => (requestParameters n kd kp).B) :=
  envelope_div (envelope_const 162) gridMargin_envelope

theorem signThreshold_linear :
    LinearBound (fun n kd kp => (requestParameters n kd kp).jstar) :=
  linear_log2ceil
    (envelope_div (envelope_mul (envelope_const 8) blockCondition_envelope)
      projectorError_envelope).1 (by
        intro n kd kp hv
        have hK := (valid_parameters_domain n kd kp hv).condition_positive
        have ht := (valid_parameters_domain n kd kp hv).projector_positive
        positivity)

theorem blockCondition_ge_one (n kd kp : ℕ) (hv : Valid n kd kp) :
    (1 : ℝ) ≤ (requestParameters n kd kp).K := by
  change (1 : ℝ) ≤ 3*(n : ℝ)*(3*(requestParameters n kd kp).t)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hv.1
  have ht1 : (1 : ℝ) ≤ (requestParameters n kd kp).t := dyadicRootUp_ge_one _ _
  nlinarith

theorem projectorError_lt_one (n kd kp : ℕ) (hv : Valid n kd kp) :
    (requestParameters n kd kp).tau < 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hv.1
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hv.1
  have ht : (requestParameters n kd kp).tau ≤ 1/(16*(n : ℝ)) := min_le_left _ _
  have htop : 1/(16*(n : ℝ)) ≤ (1 : ℝ)/16 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith
  linarith

theorem signThreshold_positive (n kd kp : ℕ) (hv : Valid n kd kp) :
    0 < (requestParameters n kd kp).jstar :=
  scalarSignCountJ_pos _ _ (blockCondition_ge_one n kd kp hv)
    (valid_parameters_domain n kd kp hv).projector_positive
    (projectorError_lt_one n kd kp hv)

theorem NewtonCount_linear :
    LinearBound (fun n kd kp => (requestParameters n kd kp).N) :=
  linear_log2ceil
    (envelope_mul signBound_envelope (envelope_of_linear signThreshold_linear)).1 (by
      intro n kd kp hv
      have hB := (valid_parameters_domain n kd kp hv).sign_positive
      have hj : (0 : ℝ) < (requestParameters n kd kp).jstar :=
        Nat.cast_pos.mpr (signThreshold_positive n kd kp hv)
      positivity)

end SchurFormal.ControlGrowth
