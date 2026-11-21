module
public import Schur.PrecisionEnvelope
public section
namespace SchurFormal.ControlGrowth
open SchurFormal.ExplicitSchedule SchurFormal.PrecisionSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

theorem requestParameter_order (n kd kp : ℕ) :
    (requestParameters n kd kp).toData.n = n := rfl

theorem kernelBits_linear :
    LinearBound (fun n kd kp => kernelBits (requestParameters n kd kp).toData) := by
  have harg : Envelope (fun n kd kp =>
      (2 : ℝ)^20 * (n : ℝ)^6 / minimumAccuracy (requestParameters n kd kp).toData) :=
    envelope_div (envelope_mul (envelope_const ((2 : ℝ)^20))
      (envelope_pow envelope_dimension 6)) minimumAccuracy_envelope
  have hpos : ∀ n kd kp, Valid n kd kp →
      0 < (2 : ℝ)^20 * (n : ℝ)^6 / minimumAccuracy (requestParameters n kd kp).toData := by
    intro n kd kp hv
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hv.1
    have hq : 0 < minimumAccuracy (requestParameters n kd kp).toData :=
      minimumAccuracy_positive (requestParameters n kd kp).toData (valid_parameters_domain n kd kp hv)
    exact div_pos (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) 20) (pow_pos hn 6)) hq
  have h := linear_log2ceil harg.1 hpos
  simpa only [kernelBits,requestParameter_order] using h

theorem samplerBits_linear :
    LinearBound (fun n kd kp => samplerBits (requestParameters n kd kp).toData) :=
  linear_log2ceil
    (envelope_div
      (envelope_mul (envelope_mul (envelope_const ((2 : ℝ)^60))
        (envelope_pow (envelope_nat_add_one confidenceEll_linear) 2))
        (envelope_pow (envelope_nat_add_one samplerSeries_linear) 2))
      (envelope_mul entryError_envelope endpoint_envelope)).1 (by
        intro n kd kp hv
        have hz := (valid_parameters_domain n kd kp hv).sampling_positive
        have ha : 0 < dyadicValue (requestParameters n kd kp).ell := by
          unfold dyadicValue
          positivity
        positivity)

theorem coefficientBits_linear :
    LinearBound (fun n kd kp => coefficientBits (requestParameters n kd kp).toData) :=
  linear_add
    (linear_mul_const
      (linear_log2ceil
        (exponential_add (exponential_mul (exponential_const 2)
          (exponential_of_linear samplerSeries_linear)) (exponential_const 2)) (by
            intro n kd kp hv
            positivity)) 2) (linear_const 2)

theorem requestedPrecision_linear :
    LinearBound requestedPrecision :=
  linear_max kernelBits_linear (linear_max samplerBits_linear
    (linear_max (linear_add samplerWord_linear (linear_const 2))
      (linear_max coefficientBits_linear
        (linear_add (linear_add gridDepth_linear gridWord_linear) (linear_const 4)))))

end SchurFormal.ControlGrowth
