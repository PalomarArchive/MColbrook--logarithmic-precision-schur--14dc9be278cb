module
public import Schur.NativeFixedExtrema
public section
namespace SchurFormal.NativeSchedule
open NativeControl ControlGrowth ExplicitSchedule PrecisionSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

theorem twoPower_correct (k : ℕ) :
    Realises (FractionExpr.literal (2^k)) (fun _ _ _ => (2 : ℝ)^k) := by
  intro n kd kp hv
  convert realises_literal (2^k) n kd kp hv using 1 <;> norm_cast

@[expose] def accuracyExpr (i : Fin 10) : FractionExpr :=
  match i.val with
  | 0 => (.div (.literal 1) (.literal 4))
  | 1 => (.div nuExpr (.mul (.mul (.literal 64) sigmaExpr) (.add (.literal 1) (.mul gammaExpr widthFraction))))
  | 2 => (.div epsilonExpr (.mul (.mul (.literal 32) blockConditionExpr) gaussianExpr))
  | 3 => (.div localErrorExpr (.mul (.literal 128) sigmaExpr))
  | 4 => (.div deltaExpr (.mul (.literal 1024) (.natural roundsExpr)))
  | 5 => (.div (.literal 1) (.mul (.mul (.literal 64) orderFraction) blockConditionExpr))
  | 6 => (.div tauExpr (.mul (.literal 4) (.add blockConditionExpr (.literal 1))))
  | 7 => (.div (.literal 1) (.mul (.literal 16) (.power (.mul blockConditionExpr signBoundExpr) 2)))
  | 8 => (.div (.literal 1) (.mul (.mul (.mul (.literal (2^31)) (.add (.natural newtonExpr) (.literal 1))) (.power blockConditionExpr 8)) (.power signBoundExpr 16)))
  | _ => (.div tauExpr (.mul (.mul (.mul (.literal (2^16)) (.add (.natural newtonExpr) (.literal 1))) (.power blockConditionExpr 5)) (.power signBoundExpr 9)))

@[expose] def minimumAccuracyExpr : FractionExpr := minimumExprTen accuracyExpr

theorem accuracy_correct (i : Fin 10) :
    Realises (accuracyExpr i) (fun n kd kp => accuracyRow (requestParameters n kd kp).toData i) := by
  fin_cases i
  · exact (realises_div one_correct (realises_literal 4) (by
      intro n kd kp hv
      have ha := endpoint_positive n kd kp
      rcases valid_parameters_domain n kd kp hv with
        ⟨hn,hD,hsigma,hnu,hgamma,hW,heps,hK,hVG,hd,hdelta,htau,hB,hzeta⟩
      positivity))
  · exact (realises_div nu_correct (realises_mul (realises_mul (realises_literal 64) sigma_correct) (realises_add one_correct (realises_mul gamma_correct widthFraction_correct))) (by
      intro n kd kp hv
      have ha := endpoint_positive n kd kp
      rcases valid_parameters_domain n kd kp hv with
        ⟨hn,hD,hsigma,hnu,hgamma,hW,heps,hK,hVG,hd,hdelta,htau,hB,hzeta⟩
      positivity))
  · exact (realises_div epsilon_correct (realises_mul (realises_mul (realises_literal 32) blockCondition_correct) gaussian_correct) (by
      intro n kd kp hv
      have ha := endpoint_positive n kd kp
      rcases valid_parameters_domain n kd kp hv with
        ⟨hn,hD,hsigma,hnu,hgamma,hW,heps,hK,hVG,hd,hdelta,htau,hB,hzeta⟩
      positivity))
  · exact (realises_div localError_correct (realises_mul (realises_literal 128) sigma_correct) (by
      intro n kd kp hv
      have ha := endpoint_positive n kd kp
      rcases valid_parameters_domain n kd kp hv with
        ⟨hn,hD,hsigma,hnu,hgamma,hW,heps,hK,hVG,hd,hdelta,htau,hB,hzeta⟩
      positivity))
  · exact (realises_div delta_correct (realises_mul (realises_literal 1024) (realises_natural rounds_correct)) (by
      intro n kd kp hv
      have ha := endpoint_positive n kd kp
      rcases valid_parameters_domain n kd kp hv with
        ⟨hn,hD,hsigma,hnu,hgamma,hW,heps,hK,hVG,hd,hdelta,htau,hB,hzeta⟩
      positivity))
  · exact (realises_div one_correct (realises_mul (realises_mul (realises_literal 64) orderFraction_correct) blockCondition_correct) (by
      intro n kd kp hv
      have ha := endpoint_positive n kd kp
      rcases valid_parameters_domain n kd kp hv with
        ⟨hn,hD,hsigma,hnu,hgamma,hW,heps,hK,hVG,hd,hdelta,htau,hB,hzeta⟩
      positivity))
  · exact (realises_div tau_correct (realises_mul (realises_literal 4) (realises_add blockCondition_correct one_correct)) (by
      intro n kd kp hv
      have ha := endpoint_positive n kd kp
      rcases valid_parameters_domain n kd kp hv with
        ⟨hn,hD,hsigma,hnu,hgamma,hW,heps,hK,hVG,hd,hdelta,htau,hB,hzeta⟩
      positivity))
  · exact (realises_div one_correct (realises_mul (realises_literal 16) (realises_power (realises_mul blockCondition_correct signBound_correct) 2)) (by
      intro n kd kp hv
      have ha := endpoint_positive n kd kp
      rcases valid_parameters_domain n kd kp hv with
        ⟨hn,hD,hsigma,hnu,hgamma,hW,heps,hK,hVG,hd,hdelta,htau,hB,hzeta⟩
      positivity))
  · exact (realises_div one_correct (realises_mul (realises_mul (realises_mul (twoPower_correct 31) (realises_add (realises_natural newton_correct) one_correct)) (realises_power blockCondition_correct 8)) (realises_power signBound_correct 16)) (by
      intro n kd kp hv
      have ha := endpoint_positive n kd kp
      rcases valid_parameters_domain n kd kp hv with
        ⟨hn,hD,hsigma,hnu,hgamma,hW,heps,hK,hVG,hd,hdelta,htau,hB,hzeta⟩
      positivity))
  · exact (realises_div tau_correct (realises_mul (realises_mul (realises_mul (twoPower_correct 16) (realises_add (realises_natural newton_correct) one_correct)) (realises_power blockCondition_correct 5)) (realises_power signBound_correct 9)) (by
      intro n kd kp hv
      have ha := endpoint_positive n kd kp
      rcases valid_parameters_domain n kd kp hv with
        ⟨hn,hD,hsigma,hnu,hgamma,hW,heps,hK,hVG,hd,hdelta,htau,hB,hzeta⟩
      positivity))

theorem minimumAccuracy_correct :
    Realises minimumAccuracyExpr (fun n kd kp => minimumAccuracy (requestParameters n kd kp).toData) := by
  have h := minimumExprTen_correct accuracyExpr
    (fun n kd kp => accuracyRow (requestParameters n kd kp).toData) accuracy_correct
  intro n kd kp hv
  simpa only [minimumAccuracyExpr,minimumTen_accuracy] using h n kd kp hv

@[expose] def kernelArgument : FractionExpr := (.div (.mul (.literal (2^20)) (.power orderFraction 6)) minimumAccuracyExpr)
@[expose] def kernelBitsExpr : Expr := FractionExpr.rootExponent kernelArgument 1
@[expose] def samplerArgument : FractionExpr := (.div (.mul (.mul (.literal (2^60)) (.power (.add (.natural ellExpr) (.literal 1)) 2)) (.power (.add (.natural seriesExpr) (.literal 1)) 2)) (.mul zetaExpr endpointExpr))
@[expose] def samplerBitsExpr : Expr := FractionExpr.rootExponent samplerArgument 1
@[expose] def coefficientArgument : FractionExpr :=
  .add (.mul (.literal 2) (.natural seriesExpr)) (.literal 2)
@[expose] def coefficientBitsExpr : Expr :=
  .add (.mul (.literal 2) (FractionExpr.rootExponent coefficientArgument 1)) (.literal 2)
@[expose] def maximumExpr (p q : Expr) : Expr := .chooseLE p q q p
@[expose] def precisionExpr : Expr :=
  maximumExpr kernelBitsExpr (maximumExpr samplerBitsExpr
    (maximumExpr (.add wordExpr (.literal 2))
      (maximumExpr coefficientBitsExpr (.add (.add depthExpr gridWordExpr) (.literal 4)))))

theorem kernelArgument_correct :
    Realises kernelArgument (fun n kd kp =>
      (2 : ℝ)^20*(n : ℝ)^6/minimumAccuracy (requestParameters n kd kp).toData) := by
  apply realises_div (realises_mul (twoPower_correct 20) (realises_power orderFraction_correct 6))
    minimumAccuracy_correct
  intro n kd kp hv
  exact minimumAccuracy_positive _ (valid_parameters_domain n kd kp hv)

theorem kernelBits_correct :
    CountRealises kernelBitsExpr (fun n kd kp => kernelBits (requestParameters n kd kp).toData) := by
  apply count_log kernelArgument_correct
  intro n kd kp hv
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hv.1
  have hm := minimumAccuracy_positive _ (valid_parameters_domain n kd kp hv)
  exact div_pos (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 2) 20) (pow_pos hn 6)) hm

theorem samplerArgument_correct :
    Realises samplerArgument (fun n kd kp =>
      (2 : ℝ)^60*((requestParameters n kd kp).ell+1)^2*((requestParameters n kd kp).J+1)^2/
        ((requestParameters n kd kp).zeta*dyadicValue (requestParameters n kd kp).ell)) :=
  (realises_div (realises_mul (realises_mul (twoPower_correct 60) (realises_power (realises_add (realises_natural ell_correct) one_correct) 2)) (realises_power (realises_add (realises_natural series_correct) one_correct) 2)) (realises_mul zeta_correct endpoint_correct) (by
      intro n kd kp hv
      have ha := endpoint_positive n kd kp
      rcases valid_parameters_domain n kd kp hv with
        ⟨hn,hD,hsigma,hnu,hgamma,hW,heps,hK,hVG,hd,hdelta,htau,hB,hzeta⟩
      positivity))

theorem samplerBits_correct :
    CountRealises samplerBitsExpr (fun n kd kp => samplerBits (requestParameters n kd kp).toData) := by
  apply count_log samplerArgument_correct
  intro n kd kp hv
  have hz := (valid_parameters_domain n kd kp hv).sampling_positive
  have ha := endpoint_positive n kd kp
  positivity

theorem coefficientArgument_correct :
    Realises coefficientArgument (fun n kd kp => 2*((requestParameters n kd kp).J : ℝ)+2) :=
  realises_add (realises_mul (realises_literal 2) (realises_natural series_correct)) (realises_literal 2)

theorem coefficientBits_correct :
    CountRealises coefficientBitsExpr (fun n kd kp => coefficientBits (requestParameters n kd kp).toData) := by
  apply count_add (count_mul (count_literal 2) _) (count_literal 2)
  apply count_log coefficientArgument_correct
  intros
  positivity

theorem precision_correct :
    CountRealises precisionExpr (fun n kd kp => requestedPrecision n kd kp) := by
  exact count_max kernelBits_correct (count_max samplerBits_correct
    (count_max (count_add word_correct (count_literal 2))
      (count_max coefficientBits_correct (count_add (count_add depth_correct gridWord_correct) (count_literal 4)))))

end SchurFormal.NativeSchedule
