module
public import Schur.NativeScheduleMiddle
public import Schur.MagnitudeSchedule
public section
namespace SchurFormal.NativeSchedule
open NativeControl ControlGrowth ExplicitSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def endpointExpr : FractionExpr := .dyadic ellExpr
@[expose] def wordArgument : FractionExpr := .div (.literal 64) (.mul zetaExpr (.power endpointExpr 2))
@[expose] def wordExpr : Expr := FractionExpr.rootExponent wordArgument 1
@[expose] def seriesArgument : FractionExpr :=
  .div (.mul (.literal (2^16)) (.add (.natural ellExpr) (.literal 1)))
    (.mul zetaExpr endpointExpr)
@[expose] def seriesExpr : Expr := .add (.literal 32) (FractionExpr.rootExponent seriesArgument 1)
@[expose] def signBoundExpr : FractionExpr := .div (.literal 162) marginExpr
@[expose] def signThresholdArgument : FractionExpr := .div (.mul (.literal 8) blockConditionExpr) tauExpr
@[expose] def signThresholdExpr : Expr := FractionExpr.rootExponent signThresholdArgument 1
@[expose] def newtonArgument : FractionExpr := .mul signBoundExpr (.natural signThresholdExpr)
@[expose] def newtonExpr : Expr := FractionExpr.rootExponent newtonArgument 1

theorem endpoint_correct :
    Realises endpointExpr (fun n kd kp => dyadicValue (requestParameters n kd kp).ell) :=
  realises_dyadic ell_correct

theorem endpoint_positive (n kd kp : ℕ) :
    0 < dyadicValue (requestParameters n kd kp).ell := by
  unfold dyadicValue
  positivity

theorem wordArgument_correct :
    Realises wordArgument (fun n kd kp =>
      64/((requestParameters n kd kp).zeta*dyadicValue (requestParameters n kd kp).ell^2)) := by
  apply realises_div (realises_literal 64) (realises_mul zeta_correct (realises_power endpoint_correct 2))
  intro n kd kp hv
  have hz := (valid_parameters_domain n kd kp hv).sampling_positive
  have ha := endpoint_positive n kd kp
  positivity

theorem word_correct : CountRealises wordExpr (fun n kd kp => (requestParameters n kd kp).mU) := by
  apply count_log wordArgument_correct
  intro n kd kp hv
  have hz := (valid_parameters_domain n kd kp hv).sampling_positive
  have ha := endpoint_positive n kd kp
  positivity

theorem seriesArgument_correct :
    Realises seriesArgument (fun n kd kp =>
      (2 : ℝ)^16*((requestParameters n kd kp).ell+1)/
        ((requestParameters n kd kp).zeta*dyadicValue (requestParameters n kd kp).ell)) := by
  have hc : Realises (FractionExpr.literal (2^16)) (fun _ _ _ => (2 : ℝ)^16) := by
    intro n kd kp hv
    convert realises_literal (2^16) n kd kp hv using 1 <;> norm_num
  apply realises_div
    (realises_mul hc (realises_add (realises_natural ell_correct) one_correct))
    (realises_mul zeta_correct endpoint_correct)
  intro n kd kp hv
  have hz := (valid_parameters_domain n kd kp hv).sampling_positive
  have ha := endpoint_positive n kd kp
  positivity

theorem series_correct : CountRealises seriesExpr (fun n kd kp => (requestParameters n kd kp).J) := by
  apply count_add (count_literal 32)
  apply count_log seriesArgument_correct
  intro n kd kp hv
  have hz := (valid_parameters_domain n kd kp hv).sampling_positive
  have ha := endpoint_positive n kd kp
  positivity

theorem signBound_correct : Realises signBoundExpr (fun n kd kp => (requestParameters n kd kp).B) := by
  apply realises_div (realises_literal 162) margin_correct
  intro n kd kp hv
  change 0 < 8*dyadicValue (requestParameters n kd kp).H*
    (requestParameters n kd kp).beta/(8*(n : ℝ))
  have hh : 0 < dyadicValue (requestParameters n kd kp).H := by unfold dyadicValue; positivity
  have hb := beta_positive n kd kp
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hv.1
  positivity

theorem signThresholdArgument_correct :
    Realises signThresholdArgument (fun n kd kp =>
      8*(requestParameters n kd kp).K/(requestParameters n kd kp).tau) :=
  realises_div (realises_mul (realises_literal 8) blockCondition_correct) tau_correct
    (fun n kd kp hv => (valid_parameters_domain n kd kp hv).projector_positive)

theorem signThreshold_correct :
    CountRealises signThresholdExpr (fun n kd kp => (requestParameters n kd kp).jstar) := by
  apply count_log signThresholdArgument_correct
  intro n kd kp hv
  have hK := (valid_parameters_domain n kd kp hv).condition_positive
  have ht := (valid_parameters_domain n kd kp hv).projector_positive
  positivity

theorem newtonArgument_correct :
    Realises newtonArgument (fun n kd kp =>
      (requestParameters n kd kp).B*((requestParameters n kd kp).jstar : ℝ)) :=
  realises_mul signBound_correct (realises_natural signThreshold_correct)

theorem newton_correct : CountRealises newtonExpr (fun n kd kp => (requestParameters n kd kp).N) := by
  apply count_log newtonArgument_correct
  intro n kd kp hv
  have hB := (valid_parameters_domain n kd kp hv).sign_positive
  have hj : (0 : ℝ) < (requestParameters n kd kp).jstar :=
    Nat.cast_pos.mpr (signThreshold_positive n kd kp hv)
  positivity

end SchurFormal.NativeSchedule
