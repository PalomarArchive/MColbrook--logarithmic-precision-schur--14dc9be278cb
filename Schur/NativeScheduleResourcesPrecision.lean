module
public import Schur.NativeScheduleResourcesMiddle
public import Schur.NativeScheduleMagnitude
public section
namespace SchurFormal.NativeSchedule
open NativeControl ControlGrowth ExplicitSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem minimumExprTen_resources (f : Fin 10 → FractionExpr)
    (h : ∀ i, FractionResources (f i)) : FractionResources (minimumExprTen f) :=
  fraction_resources_min (h 0) (fraction_resources_min (h 1) (fraction_resources_min (h 2) (fraction_resources_min (h 3) (fraction_resources_min (h 4) (fraction_resources_min (h 5) (fraction_resources_min (h 6) (fraction_resources_min (h 7) (fraction_resources_min (h 8) (h 9)))))))))

theorem accuracy_resources (i : Fin 10) : FractionResources (accuracyExpr i) := by
  fin_cases i
  · exact (fraction_resources_div (fraction_resources_literal 1) (fraction_resources_literal 4))
  · exact (fraction_resources_div nu_resources (fraction_resources_mul (fraction_resources_mul (fraction_resources_literal 64) sigma_resources) (fraction_resources_add (fraction_resources_literal 1) (fraction_resources_mul gamma_resources widthFraction_resources))))
  · exact (fraction_resources_div epsilon_resources (fraction_resources_mul (fraction_resources_mul (fraction_resources_literal 32) blockCondition_resources) gaussian_resources))
  · exact (fraction_resources_div localError_resources (fraction_resources_mul (fraction_resources_literal 128) sigma_resources))
  · exact (fraction_resources_div delta_resources (fraction_resources_mul (fraction_resources_literal 1024) (fraction_resources_natural rounds_resources)))
  · exact (fraction_resources_div (fraction_resources_literal 1) (fraction_resources_mul (fraction_resources_mul (fraction_resources_literal 64) orderFraction_resources) blockCondition_resources))
  · exact (fraction_resources_div tau_resources (fraction_resources_mul (fraction_resources_literal 4) (fraction_resources_add blockCondition_resources (fraction_resources_literal 1))))
  · exact (fraction_resources_div (fraction_resources_literal 1) (fraction_resources_mul (fraction_resources_literal 16) (fraction_resources_power (fraction_resources_mul blockCondition_resources signBound_resources) 2)))
  · exact (fraction_resources_div (fraction_resources_literal 1) (fraction_resources_mul (fraction_resources_mul (fraction_resources_mul (fraction_resources_literal (2^31)) (fraction_resources_add (fraction_resources_natural newton_resources) (fraction_resources_literal 1))) (fraction_resources_power blockCondition_resources 8)) (fraction_resources_power signBound_resources 16)))
  · exact (fraction_resources_div tau_resources (fraction_resources_mul (fraction_resources_mul (fraction_resources_mul (fraction_resources_literal (2^16)) (fraction_resources_add (fraction_resources_natural newton_resources) (fraction_resources_literal 1))) (fraction_resources_power blockCondition_resources 5)) (fraction_resources_power signBound_resources 9)))

theorem minimumAccuracy_resources : FractionResources minimumAccuracyExpr :=
  minimumExprTen_resources accuracyExpr accuracy_resources

theorem kernelArgument_resources : FractionResources kernelArgument :=
  fraction_resources_div
    (fraction_resources_mul (fraction_resources_literal (2^20)) (fraction_resources_power orderFraction_resources 6))
    minimumAccuracy_resources

theorem kernelBits_resources : Resources kernelBitsExpr :=
  root_resources_of_count 1 kernelArgument_resources.1 kernelArgument_resources.2 kernelBits_correct

theorem samplerArgument_resources : FractionResources samplerArgument :=
  (fraction_resources_div (fraction_resources_mul (fraction_resources_mul (fraction_resources_literal (2^60)) (fraction_resources_power (fraction_resources_add (fraction_resources_natural ell_resources) (fraction_resources_literal 1)) 2)) (fraction_resources_power (fraction_resources_add (fraction_resources_natural series_resources) (fraction_resources_literal 1)) 2)) (fraction_resources_mul zeta_resources endpoint_resources))

theorem samplerBits_resources : Resources samplerBitsExpr :=
  root_resources_of_count 1 samplerArgument_resources.1 samplerArgument_resources.2 samplerBits_correct

theorem coefficientArgument_resources : FractionResources coefficientArgument :=
  fraction_resources_add
    (fraction_resources_mul (fraction_resources_literal 2) (fraction_resources_natural series_resources))
    (fraction_resources_literal 2)

theorem coefficientBits_resources : Resources coefficientBitsExpr :=
  resources_add
    (resources_mul (resources_literal 2)
      (resources_root 1 coefficientArgument_resources.1 coefficientArgument_resources.2
        (fun n kd kp hv => (coefficientBits_correct n kd kp hv).2.1.2)))
    (resources_literal 2)

theorem maximumExpr_resources {e f : Expr} (he : Resources e) (hf : Resources f) :
    Resources (maximumExpr e f) :=
  resources_choose he hf hf he

theorem precision_resources : Resources precisionExpr :=
  maximumExpr_resources kernelBits_resources
    (maximumExpr_resources samplerBits_resources
      (maximumExpr_resources (resources_add word_resources (resources_literal 2))
        (maximumExpr_resources coefficientBits_resources
          (resources_add (resources_add depth_resources gridWord_resources) (resources_literal 4)))))

theorem maximumExprFourteen_resources (f : Fin 14 → FractionExpr)
    (h : ∀ i, FractionResources (f i)) : FractionResources (maximumExprFourteen f) :=
  fraction_resources_max (h 0) (fraction_resources_max (h 1) (fraction_resources_max (h 2) (fraction_resources_max (h 3) (fraction_resources_max (h 4) (fraction_resources_max (h 5) (fraction_resources_max (h 6) (fraction_resources_max (h 7) (fraction_resources_max (h 8) (fraction_resources_max (h 9) (fraction_resources_max (h 10) (fraction_resources_max (h 11) (fraction_resources_max (h 12) (h 13)))))))))))))

theorem magnitudeRow_resources (i : Fin 14) : FractionResources (magnitudeExpr i) := by
  fin_cases i
  · exact fraction_resources_literal (2^40)
  · exact fraction_resources_power (fraction_resources_literal (2^20)) 100
  · exact orderFraction_resources
  · exact blockCondition_resources
  · exact signBound_resources
  · exact gaussian_resources
  · exact fraction_resources_inv nu_resources
  · exact fraction_resources_inv margin_resources
  · exact fraction_resources_inv range_resources
  · exact fraction_resources_inv zeta_resources
  · exact fraction_resources_inv tau_resources
  · exact fraction_resources_inv localError_resources
  · exact fraction_resources_natural rounds_resources
  · exact fraction_resources_natural series_resources

theorem magnitudeBase_resources : FractionResources magnitudeBaseExpr :=
  maximumExprFourteen_resources magnitudeExpr magnitudeRow_resources

theorem magnitudeExponent_resources : Resources magnitudeExponentExpr :=
  root_resources_of_count 1 magnitudeBase_resources.1 magnitudeBase_resources.2 magnitudeExponent_correct

end SchurFormal.NativeSchedule
