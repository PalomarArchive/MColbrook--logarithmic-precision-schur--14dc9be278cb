module
public import Schur.NativeScheduleBase
public import Schur.ScheduleLateGrowth
public section
namespace SchurFormal.NativeSchedule
open NativeControl ControlGrowth ExplicitSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def K0Expr : FractionExpr := .mul (.literal 3) conditionExpr
@[expose] def g0Expr : FractionExpr := .div gapExpr (.literal 2)
@[expose] def nuExpr : FractionExpr :=
  .minimum (.div deltaExpr (.literal 48))
    (.div gapExpr (.mul (.mul (.literal 32) sigmaExpr) conditionExpr))
@[expose] def depthArgument : FractionExpr := .div (.literal 64) gapExpr
@[expose] def depthExpr : Expr := FractionExpr.rootExponent depthArgument 1
@[expose] def roundsExpr : Expr := .mul (.literal 2) depthExpr
@[expose] def gridStepExpr : FractionExpr := .mul (.literal 8) (.dyadic depthExpr)
@[expose] def blockConditionExpr : FractionExpr := .mul (.mul (.literal 3) orderFraction) K0Expr
@[expose] def marginExpr : FractionExpr :=
  .div (.mul gridStepExpr betaExpr) (.mul (.literal 8) orderFraction)
@[expose] def gridWordArgument : FractionExpr := .div (.mul (.literal 8) orderFraction) betaExpr
@[expose] def gridWordExpr : Expr := FractionExpr.rootExponent gridWordArgument 1
@[expose] def globalErrorExpr : FractionExpr :=
  .minimum (.div deltaExpr (.literal 12))
    (.minimum (.div g0Expr (.mul (.mul (.literal 32) sigmaExpr) K0Expr))
      (.div marginExpr (.mul (.literal 4) K0Expr)))
@[expose] def localErrorExpr : FractionExpr :=
  .minimum (.div globalErrorExpr (.natural roundsExpr))
    (.div marginExpr (.mul (.mul (.literal 16) orderFraction) blockConditionExpr))
@[expose] def rangeArgument : FractionExpr := .div betaExpr (.power orderFraction 3)
@[expose] def rangeExpr : FractionExpr := .rootDown rangeArgument 2
@[expose] def epsilonExpr : FractionExpr := .div (.mul rangeExpr localErrorExpr) (.literal 64)
@[expose] def tauExpr : FractionExpr :=
  .minimum (.div (.literal 1) (.mul (.literal 16) orderFraction))
    (.div epsilonExpr (.mul (.literal 4) gaussianExpr))
@[expose] def zetaExpr : FractionExpr :=
  .minimum (.div (.literal 1) (.literal 4))
    (.minimum (.div epsilonExpr (.mul (.mul (.literal 16) blockConditionExpr) orderFraction))
      (.div nuExpr (.mul (.mul (.literal 8) gammaExpr) sigmaExpr)))

theorem one_correct : Realises (FractionExpr.literal 1) (fun _ _ _ => (1 : ℝ)) := by
  intro n kd kp hv
  simpa only [Nat.cast_one] using realises_literal 1 n kd kp hv

theorem K0_correct : Realises K0Expr (fun n kd kp => (requestParameters n kd kp).K0) :=
  realises_mul (realises_literal 3) condition_correct

theorem g0_correct : Realises g0Expr (fun n kd kp => (requestParameters n kd kp).g0) :=
  realises_div gap_correct (realises_literal 2) (by intros; norm_num)

theorem nu_correct : Realises nuExpr (fun n kd kp => (requestParameters n kd kp).nu) := by
  apply realises_min
  · exact realises_div delta_correct (realises_literal 48) (by intros; norm_num)
  · apply realises_div gap_correct
      (realises_mul (realises_mul (realises_literal 32) sigma_correct) condition_correct)
    intro n kd kp hv
    have hs := (valid_parameters_domain n kd kp hv).sigma_positive
    have ht := condition_positive n kd kp
    positivity

theorem depthArgument_correct :
    Realises depthArgument (fun n kd kp => 64/(requestParameters n kd kp).r) :=
  realises_div (realises_literal 64) gap_correct (fun n kd kp _ => gap_positive n kd kp)

theorem depth_correct : CountRealises depthExpr (fun n kd kp => (requestParameters n kd kp).H) := by
  apply count_log depthArgument_correct
  intro n kd kp hv
  have hr := gap_positive n kd kp
  positivity

theorem rounds_correct : CountRealises roundsExpr (fun n kd kp => (requestParameters n kd kp).D) :=
  count_mul (count_literal 2) depth_correct

theorem gridStep_correct :
    Realises gridStepExpr (fun n kd kp => (requestParameters n kd kp).gridStep) :=
  realises_mul (realises_literal 8) (realises_dyadic depth_correct)

theorem blockCondition_correct :
    Realises blockConditionExpr (fun n kd kp => (requestParameters n kd kp).K) :=
  realises_mul (realises_mul (realises_literal 3) orderFraction_correct) K0_correct

theorem margin_correct : Realises marginExpr (fun n kd kp => (requestParameters n kd kp).eta) := by
  apply realises_div (realises_mul gridStep_correct beta_correct)
    (realises_mul (realises_literal 8) orderFraction_correct)
  intro n kd kp hv
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hv.1
  positivity

theorem gridWordArgument_correct :
    Realises gridWordArgument (fun n kd kp => 8*(n : ℝ)/(requestParameters n kd kp).beta) :=
  realises_div (realises_mul (realises_literal 8) orderFraction_correct) beta_correct
    (fun n kd kp _ => beta_positive n kd kp)

theorem gridWord_correct :
    CountRealises gridWordExpr (fun n kd kp => (requestParameters n kd kp).mG) := by
  apply count_log gridWordArgument_correct
  intro n kd kp hv
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hv.1
  have hb := beta_positive n kd kp
  positivity

theorem globalError_correct :
    Realises globalErrorExpr (fun n kd kp => (requestParameters n kd kp).mu) := by
  apply realises_min
  · exact realises_div delta_correct (realises_literal 12) (by intros; norm_num)
  · apply realises_min
    · apply realises_div g0_correct
        (realises_mul (realises_mul (realises_literal 32) sigma_correct) K0_correct)
      intro n kd kp hv
      have hs := (valid_parameters_domain n kd kp hv).sigma_positive
      have ht := condition_positive n kd kp
      change 0 < 32*(requestParameters n kd kp).sigma*(3*(requestParameters n kd kp).t)
      positivity
    · apply realises_div margin_correct (realises_mul (realises_literal 4) K0_correct)
      intro n kd kp hv
      have ht := condition_positive n kd kp
      change 0 < 4*(3*(requestParameters n kd kp).t)
      positivity

theorem localError_correct :
    Realises localErrorExpr (fun n kd kp => (requestParameters n kd kp).d) := by
  apply realises_min
  · apply realises_div globalError_correct (realises_natural rounds_correct)
    intro n kd kp hv
    exact Nat.cast_pos.mpr (valid_parameters_domain n kd kp hv).depth_positive
  · apply realises_div margin_correct
      (realises_mul (realises_mul (realises_literal 16) orderFraction_correct) blockCondition_correct)
    intro n kd kp hv
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hv.1
    have hK := (valid_parameters_domain n kd kp hv).condition_positive
    positivity

theorem rangeArgument_correct :
    Realises rangeArgument (fun n kd kp => (requestParameters n kd kp).beta/(n : ℝ)^3) := by
  apply realises_div beta_correct (realises_power orderFraction_correct 3)
  intro n kd kp hv
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hv.1
  positivity

theorem range_correct : Realises rangeExpr (fun n kd kp => (requestParameters n kd kp).s) := by
  apply realises_rootDown rangeArgument_correct 2 (by norm_num)
  · intro n kd kp hv
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hv.1
    have hb := beta_positive n kd kp
    positivity
  · intro n kd kp hv
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast hv.1
    have hn3 := one_le_pow₀ (n:=3) hn
    have hb : (requestParameters n kd kp).beta < 1 := by
      change dyadicValue kp/8 < 1
      have hp := dyadicValue_lt_half kp hv.2.2
      linarith
    exact (div_le_one (by positivity)).mpr (hb.le.trans hn3)

theorem epsilon_correct :
    Realises epsilonExpr (fun n kd kp => (requestParameters n kd kp).epsilon) :=
  realises_div (realises_mul range_correct localError_correct) (realises_literal 64) (by intros; norm_num)

theorem tau_correct : Realises tauExpr (fun n kd kp => (requestParameters n kd kp).tau) := by
  apply realises_min
  · apply realises_div one_correct (realises_mul (realises_literal 16) orderFraction_correct)
    intro n kd kp hv
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hv.1
    positivity
  · apply realises_div epsilon_correct (realises_mul (realises_literal 4) gaussian_correct)
    intro n kd kp hv
    have hg := (valid_parameters_domain n kd kp hv).gaussian_positive
    positivity

theorem zeta_correct : Realises zetaExpr (fun n kd kp => (requestParameters n kd kp).zeta) := by
  apply realises_min
  · exact realises_div one_correct (realises_literal 4) (by intros; norm_num)
  · apply realises_min
    · apply realises_div epsilon_correct
        (realises_mul (realises_mul (realises_literal 16) blockCondition_correct) orderFraction_correct)
      intro n kd kp hv
      have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hv.1
      have hK := (valid_parameters_domain n kd kp hv).condition_positive
      positivity
    · apply realises_div nu_correct
        (realises_mul (realises_mul (realises_literal 8) gamma_correct) sigma_correct)
      intro n kd kp hv
      have hg := gamma_positive n kd kp hv
      have hs := (valid_parameters_domain n kd kp hv).sigma_positive
      positivity

end SchurFormal.NativeSchedule
