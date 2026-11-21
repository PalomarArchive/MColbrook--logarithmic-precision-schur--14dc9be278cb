module
public import Schur.NativeScheduleResourcesBase
public section
namespace SchurFormal.NativeSchedule
open NativeControl ControlGrowth ExplicitSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem K0_resources : FractionResources K0Expr :=
  fraction_resources_mul (fraction_resources_literal 3) condition_resources
theorem g0_resources : FractionResources g0Expr :=
  fraction_resources_div gap_resources (fraction_resources_literal 2)
theorem nu_resources : FractionResources nuExpr :=
  fraction_resources_min (fraction_resources_div delta_resources (fraction_resources_literal 48))
    (fraction_resources_div gap_resources
      (fraction_resources_mul (fraction_resources_mul (fraction_resources_literal 32) sigma_resources) condition_resources))
theorem depthArgument_resources : FractionResources depthArgument :=
  fraction_resources_div (fraction_resources_literal 64) gap_resources
theorem depth_resources : Resources depthExpr :=
  root_resources_of_count 1 depthArgument_resources.1 depthArgument_resources.2 depth_correct
theorem depth_value_linear :
    LinearBound (fun n kd kp => eval (inputData n kd kp) depthExpr) :=
  count_linear depth_correct gridDepth_linear
theorem rounds_resources : Resources roundsExpr :=
  resources_mul (resources_literal 2) depth_resources
theorem gridStep_resources : FractionResources gridStepExpr :=
  fraction_resources_mul (fraction_resources_literal 8) (fraction_resources_dyadic depth_resources depth_value_linear)
theorem blockCondition_resources : FractionResources blockConditionExpr :=
  fraction_resources_mul (fraction_resources_mul (fraction_resources_literal 3) orderFraction_resources) K0_resources
theorem margin_resources : FractionResources marginExpr :=
  fraction_resources_div (fraction_resources_mul gridStep_resources beta_resources)
    (fraction_resources_mul (fraction_resources_literal 8) orderFraction_resources)
theorem gridWordArgument_resources : FractionResources gridWordArgument :=
  fraction_resources_div (fraction_resources_mul (fraction_resources_literal 8) orderFraction_resources) beta_resources
theorem gridWord_resources : Resources gridWordExpr :=
  root_resources_of_count 1 gridWordArgument_resources.1 gridWordArgument_resources.2 gridWord_correct
theorem globalError_resources : FractionResources globalErrorExpr :=
  fraction_resources_min (fraction_resources_div delta_resources (fraction_resources_literal 12))
    (fraction_resources_min
      (fraction_resources_div g0_resources
        (fraction_resources_mul (fraction_resources_mul (fraction_resources_literal 32) sigma_resources) K0_resources))
      (fraction_resources_div margin_resources (fraction_resources_mul (fraction_resources_literal 4) K0_resources)))
theorem localError_resources : FractionResources localErrorExpr :=
  fraction_resources_min (fraction_resources_div globalError_resources (fraction_resources_natural rounds_resources))
    (fraction_resources_div margin_resources
      (fraction_resources_mul (fraction_resources_mul (fraction_resources_literal 16) orderFraction_resources) blockCondition_resources))
theorem rangeArgument_resources : FractionResources rangeArgument :=
  fraction_resources_div beta_resources (fraction_resources_power orderFraction_resources 3)
theorem range_resources : FractionResources rangeExpr :=
  fraction_resources_rootDown_safe 2 rangeArgument_resources
    (fun n kd kp hv => (range_correct n kd kp hv).2.2)
theorem epsilon_resources : FractionResources epsilonExpr :=
  fraction_resources_div (fraction_resources_mul range_resources localError_resources) (fraction_resources_literal 64)
theorem tau_resources : FractionResources tauExpr :=
  fraction_resources_min
    (fraction_resources_div (fraction_resources_literal 1) (fraction_resources_mul (fraction_resources_literal 16) orderFraction_resources))
    (fraction_resources_div epsilon_resources (fraction_resources_mul (fraction_resources_literal 4) gaussian_resources))
theorem zeta_resources : FractionResources zetaExpr :=
  fraction_resources_min (fraction_resources_div (fraction_resources_literal 1) (fraction_resources_literal 4))
    (fraction_resources_min
      (fraction_resources_div epsilon_resources
        (fraction_resources_mul (fraction_resources_mul (fraction_resources_literal 16) blockCondition_resources) orderFraction_resources))
      (fraction_resources_div nu_resources
        (fraction_resources_mul (fraction_resources_mul (fraction_resources_literal 8) gamma_resources) sigma_resources)))

theorem endpoint_resources : FractionResources endpointExpr :=
  fraction_resources_dyadic ell_resources ell_value_linear
theorem wordArgument_resources : FractionResources wordArgument :=
  fraction_resources_div (fraction_resources_literal 64)
    (fraction_resources_mul zeta_resources (fraction_resources_power endpoint_resources 2))
theorem word_resources : Resources wordExpr :=
  root_resources_of_count 1 wordArgument_resources.1 wordArgument_resources.2 word_correct
theorem seriesArgument_resources : FractionResources seriesArgument :=
  fraction_resources_div
    (fraction_resources_mul (fraction_resources_literal (2^16))
      (fraction_resources_add (fraction_resources_natural ell_resources) (fraction_resources_literal 1)))
    (fraction_resources_mul zeta_resources endpoint_resources)
theorem series_resources : Resources seriesExpr :=
  resources_add (resources_literal 32)
    (resources_root 1 seriesArgument_resources.1 seriesArgument_resources.2
      (fun n kd kp hv => (series_correct n kd kp hv).2.2))
theorem signBound_resources : FractionResources signBoundExpr :=
  fraction_resources_div (fraction_resources_literal 162) margin_resources
theorem signThresholdArgument_resources : FractionResources signThresholdArgument :=
  fraction_resources_div (fraction_resources_mul (fraction_resources_literal 8) blockCondition_resources) tau_resources
theorem signThreshold_resources : Resources signThresholdExpr :=
  root_resources_of_count 1 signThresholdArgument_resources.1 signThresholdArgument_resources.2 signThreshold_correct
theorem newtonArgument_resources : FractionResources newtonArgument :=
  fraction_resources_mul signBound_resources (fraction_resources_natural signThreshold_resources)
theorem newton_resources : Resources newtonExpr :=
  root_resources_of_count 1 newtonArgument_resources.1 newtonArgument_resources.2 newton_correct

end SchurFormal.NativeSchedule
