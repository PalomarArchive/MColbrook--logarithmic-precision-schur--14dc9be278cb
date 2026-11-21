module
public import Schur.NativeFractionResources
public import Schur.NativeSchedulePrecision
public section
namespace SchurFormal.NativeSchedule
open NativeControl ControlGrowth ExplicitSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem order_resources : Resources orderExpr := resources_input 0
theorem deltaExponent_resources : Resources deltaExponentExpr := resources_input 1
theorem failureExponent_resources : Resources failureExponentExpr := resources_input 2
theorem orderFraction_resources : FractionResources orderFraction :=
  fraction_resources_natural order_resources

theorem deltaExponent_linear :
    LinearBound (fun n kd kp => eval (inputData n kd kp) deltaExponentExpr) := by
  apply count_linear deltaExponent_correct
  exact ⟨1,fun n kd kp _ => by simpa only [one_mul] using (exponent_le_inputScale n kd kp).1⟩

theorem failureExponent_linear :
    LinearBound (fun n kd kp => eval (inputData n kd kp) failureExponentExpr) := by
  apply count_linear failureExponent_correct
  exact ⟨1,fun n kd kp _ => by simpa only [one_mul] using (exponent_le_inputScale n kd kp).2⟩

theorem delta_resources : FractionResources deltaExpr :=
  fraction_resources_dyadic deltaExponent_resources deltaExponent_linear
theorem failure_resources : FractionResources failureExpr :=
  fraction_resources_dyadic failureExponent_resources failureExponent_linear
theorem beta_resources : FractionResources betaExpr :=
  fraction_resources_div failure_resources (fraction_resources_literal 8)
theorem ellArgument_resources : FractionResources ellArgument :=
  fraction_resources_div
    (fraction_resources_mul (fraction_resources_literal 8) (fraction_resources_power orderFraction_resources 3))
    beta_resources

theorem ellLog_resources :
    Resources (FractionExpr.rootExponent ellArgument 1) :=
  resources_root 1 ellArgument_resources.1 ellArgument_resources.2
    (fun n kd kp hv => (ell_correct n kd kp hv).2.2.1)

theorem ell_resources : Resources ellExpr :=
  resources_choose (resources_literal 19) ellLog_resources ellLog_resources (resources_literal 19)

theorem ell_value_linear :
    LinearBound (fun n kd kp => eval (inputData n kd kp) ellExpr) :=
  count_linear ell_correct confidenceEll_linear

theorem width_resources : Resources widthExpr := resources_sqrt ell_resources
theorem widthFraction_resources : FractionResources widthFraction :=
  fraction_resources_natural width_resources
theorem gaussian_resources : FractionResources gaussianExpr :=
  fraction_resources_mul orderFraction_resources widthFraction_resources
theorem sigmaArgument_resources : Resources sigmaArgument :=
  resources_mul order_resources (resources_literal (2^128))
theorem sigma_resources : FractionResources sigmaExpr :=
  fraction_resources_div
    (fraction_resources_natural (resources_sqrt sigmaArgument_resources))
    (fraction_resources_literal (2^64))

theorem amplitudeArgument_resources :
    FractionResources (FractionExpr.mul (FractionExpr.literal 16) gaussianExpr) :=
  fraction_resources_mul (fraction_resources_literal 16) gaussian_resources

theorem amplitudeExponent_resources : Resources amplitudeExponentExpr :=
  root_resources_of_count 1 amplitudeArgument_resources.1 amplitudeArgument_resources.2 amplitudeExponent_correct

theorem amplitudeExponent_linear :
    LinearBound (fun n kd kp => eval (inputData n kd kp) amplitudeExponentExpr) :=
  root_value_linear_of_safe 1 amplitudeArgument_resources.1
    (fun n kd kp hv => (amplitudeExponent_correct n kd kp hv).2)

theorem gamma_resources : FractionResources gammaExpr :=
  fraction_resources_mul delta_resources
    (fraction_resources_dyadic amplitudeExponent_resources amplitudeExponent_linear)

theorem conditionArgument_resources : FractionResources conditionArgument :=
  fraction_resources_div
    (fraction_resources_mul (fraction_resources_literal 9) (fraction_resources_power orderFraction_resources 3))
    (fraction_resources_mul (fraction_resources_power gamma_resources 2) beta_resources)

theorem condition_resources : FractionResources conditionExpr :=
  fraction_resources_rootUp_safe 2 conditionArgument_resources
    (fun n kd kp hv => (condition_correct n kd kp hv).2.1)

theorem gapArgument_resources : FractionResources gapArgument :=
  fraction_resources_div
    (fraction_resources_mul beta_resources (fraction_resources_power gamma_resources 8))
    (fraction_resources_mul
      (fraction_resources_mul (fraction_resources_literal 576) (fraction_resources_power condition_resources 8))
      (fraction_resources_power orderFraction_resources 8))

theorem gap_resources : FractionResources gapExpr :=
  fraction_resources_rootDown_safe 6 gapArgument_resources
    (fun n kd kp hv => (gap_correct n kd kp hv).2.2)

end SchurFormal.NativeSchedule
