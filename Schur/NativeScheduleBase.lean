module
public import Schur.NativeFractionCertificates
public import Schur.ScheduleMiddleGrowth
public section
namespace SchurFormal.NativeSchedule
open NativeControl ControlGrowth ExplicitSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def orderExpr : Expr := .input 0
@[expose] def deltaExponentExpr : Expr := .input 1
@[expose] def failureExponentExpr : Expr := .input 2
@[expose] def orderFraction : FractionExpr := .natural orderExpr
@[expose] def deltaExpr : FractionExpr := .dyadic deltaExponentExpr
@[expose] def failureExpr : FractionExpr := .dyadic failureExponentExpr
@[expose] def betaExpr : FractionExpr := .div failureExpr (.literal 8)
@[expose] def ellArgument : FractionExpr :=
  .div (.mul (.literal 8) (.power orderFraction 3)) betaExpr
@[expose] def ellExpr : Expr :=
  .chooseLE (.literal 19) (.rootExponent 1 ellArgument.num ellArgument.den)
    (.rootExponent 1 ellArgument.num ellArgument.den) (.literal 19)
@[expose] def widthExpr : Expr := .ceilingSquareRoot ellExpr
@[expose] def widthFraction : FractionExpr := .natural widthExpr
@[expose] def gaussianExpr : FractionExpr := .mul orderFraction widthFraction
@[expose] def sigmaArgument : Expr := .mul orderExpr (.literal (2^128))
@[expose] def sigmaExpr : FractionExpr :=
  .div (.natural (.ceilingSquareRoot sigmaArgument)) (.literal (2^64))
@[expose] def amplitudeExponentExpr : Expr :=
  FractionExpr.rootExponent (.mul (.literal 16) gaussianExpr) 1
@[expose] def gammaExpr : FractionExpr :=
  .mul deltaExpr (.dyadic amplitudeExponentExpr)
@[expose] def conditionArgument : FractionExpr :=
  .div (.mul (.literal 9) (.power orderFraction 3))
    (.mul (.power gammaExpr 2) betaExpr)
@[expose] def conditionExpr : FractionExpr := .rootUp conditionArgument 2
@[expose] def gapArgument : FractionExpr :=
  .div (.mul betaExpr (.power gammaExpr 8))
    (.mul (.mul (.literal 576) (.power conditionExpr 8)) (.power orderFraction 8))
@[expose] def gapExpr : FractionExpr := .rootDown gapArgument 6

theorem order_correct : CountRealises orderExpr (fun n _ _ => n) := by
  simpa only [orderExpr,inputData,Matrix.cons_val_zero] using count_input 0

theorem deltaExponent_correct : CountRealises deltaExponentExpr (fun _ kd _ => kd) := by
  simpa [deltaExponentExpr,inputData] using count_input 1

theorem failureExponent_correct : CountRealises failureExponentExpr (fun _ _ kp => kp) := by
  simpa [failureExponentExpr,inputData] using count_input 2

theorem orderFraction_correct : Realises orderFraction (fun n _ _ => (n : ℝ)) :=
  realises_natural order_correct

theorem delta_correct : Realises deltaExpr (fun _ kd _ => dyadicValue kd) :=
  realises_dyadic deltaExponent_correct

theorem failure_correct : Realises failureExpr (fun _ _ kp => dyadicValue kp) :=
  realises_dyadic failureExponent_correct

theorem beta_correct :
    Realises betaExpr (fun n kd kp => (requestParameters n kd kp).beta) := by
  exact realises_div failure_correct (realises_literal 8) (by intros; norm_num)

theorem ellArgument_correct :
    Realises ellArgument (fun n kd kp => 8*(n : ℝ)^3/(requestParameters n kd kp).beta) :=
  realises_div (realises_mul (realises_literal 8) (realises_power orderFraction_correct 3))
    beta_correct (fun n kd kp _ => beta_positive n kd kp)

theorem ell_correct :
    CountRealises ellExpr (fun n kd kp => (requestParameters n kd kp).ell) := by
  apply count_max (count_literal 19)
  apply count_log ellArgument_correct
  intro n kd kp hv
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hv.1
  have hb := beta_positive n kd kp
  positivity

theorem width_correct :
    CountRealises widthExpr (fun n _ kp => cutoffWidth n (dyadicValue kp)) := by
  have hh := count_sqrt ell_correct (by
    intro n kd kp hv
    change 0 < confidenceEll n (dyadicValue kp/8)
    have h : 19 ≤ confidenceEll n (dyadicValue kp/8) := le_max_left _ _
    omega)
  change CountRealises widthExpr (fun n kd kp => Nat.ceil (Real.sqrt (requestParameters n kd kp).ell))
  intro n kd kp hv
  simpa only [widthExpr,SelectorVM.ceilingSqrt_eq_realCeil] using hh n kd kp hv

theorem widthFraction_correct :
    Realises widthFraction (fun n kd kp => (requestParameters n kd kp).W) :=
  realises_natural width_correct

theorem gaussian_correct :
    Realises gaussianExpr (fun n kd kp => (requestParameters n kd kp).VG) :=
  realises_mul orderFraction_correct widthFraction_correct

theorem sigma_correct :
    Realises sigmaExpr (fun n kd kp => (requestParameters n kd kp).sigma) := by
  apply realises_div
  · apply realises_natural
    apply count_sqrt (count_mul order_correct (count_literal (2^128)))
    intro n kd kp hv
    exact Nat.mul_pos hv.1 (by positivity)
  · intro n kd kp hv
    convert realises_literal (2^64) n kd kp hv using 1 <;> norm_num
  · intros
    positivity

theorem amplitudeExponent_correct :
    CountRealises amplitudeExponentExpr (fun n kd kp =>
      Nat.ceil (Real.log (16*(requestParameters n kd kp).VG)/Real.log 2)) := by
  apply count_log (realises_mul (realises_literal 16) gaussian_correct)
  intro n kd kp hv
  have hvg := (valid_parameters_domain n kd kp hv).gaussian_positive
  positivity

theorem gamma_correct :
    Realises gammaExpr (fun n kd kp => (requestParameters n kd kp).gamma) := by
  exact realises_mul delta_correct (realises_dyadic amplitudeExponent_correct)

theorem conditionArgument_correct :
    Realises conditionArgument (fun n kd kp =>
      9*(n : ℝ)^3/((requestParameters n kd kp).gamma^2*(requestParameters n kd kp).beta)) := by
  apply realises_div (realises_mul (realises_literal 9) (realises_power orderFraction_correct 3))
    (realises_mul (realises_power gamma_correct 2) beta_correct)
  intro n kd kp hv
  have hg := gamma_positive n kd kp hv
  have hb := beta_positive n kd kp
  positivity

theorem condition_correct :
    Realises conditionExpr (fun n kd kp => (requestParameters n kd kp).t) := by
  apply realises_rootUp conditionArgument_correct 2 (by norm_num)
  intro n kd kp hv
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hv.1
  have hg := gamma_positive n kd kp hv
  have hb := beta_positive n kd kp
  positivity

theorem gapArgument_correct :
    Realises gapArgument (fun n kd kp =>
      (requestParameters n kd kp).beta*(requestParameters n kd kp).gamma^8/
        (576*(requestParameters n kd kp).t^8*(n : ℝ)^8)) := by
  apply realises_div (realises_mul beta_correct (realises_power gamma_correct 8))
    (realises_mul (realises_mul (realises_literal 576) (realises_power condition_correct 8))
      (realises_power orderFraction_correct 8))
  intro n kd kp hv
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hv.1
  have ht := condition_positive n kd kp
  positivity

theorem gapArgument_positive (n kd kp : ℕ) (hv : Valid n kd kp) :
    0 < (requestParameters n kd kp).beta*(requestParameters n kd kp).gamma^8/
        (576*(requestParameters n kd kp).t^8*(n : ℝ)^8) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hv.1
  have ht := condition_positive n kd kp
  have hg := gamma_positive n kd kp hv
  have hb := beta_positive n kd kp
  positivity

theorem gapArgument_le_one (n kd kp : ℕ) (hv : Valid n kd kp) :
    (requestParameters n kd kp).beta*(requestParameters n kd kp).gamma^8/
        (576*(requestParameters n kd kp).t^8*(n : ℝ)^8) ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hv.1
  have hb : (requestParameters n kd kp).beta ≤ 1 := by
    change dyadicValue kp / 8 ≤ 1
    have h := dyadicValue_lt_half kp hv.2.2
    linarith
  have hg := amplitude_domain n hv.1 (dyadicValue kd) (dyadicValue kp)
    (by unfold dyadicValue; positivity) (dyadicValue_lt_half kd hv.2.1)
  change 0 < (requestParameters n kd kp).gamma ∧ (requestParameters n kd kp).gamma ≤ 1 at hg
  have ht : 1 ≤ (requestParameters n kd kp).t := dyadicRootUp_ge_one _ _
  have hnum : (requestParameters n kd kp).beta*(requestParameters n kd kp).gamma^8 ≤ 1 := by
    exact (mul_le_mul hb (pow_le_one₀ hg.1.le hg.2) (by positivity) (by norm_num)).trans (by norm_num)
  have hn8 := one_le_pow₀ (n:=8) hn1
  have ht8 := one_le_pow₀ (n:=8) ht
  have hden : 1 ≤ 576*(requestParameters n kd kp).t^8*(n : ℝ)^8 := by
    nlinarith
  apply (div_le_one (by positivity)).mpr
  exact hnum.trans hden

theorem gap_correct :
    Realises gapExpr (fun n kd kp => (requestParameters n kd kp).r) :=
  realises_rootDown gapArgument_correct 6 (by norm_num) gapArgument_positive gapArgument_le_one

end SchurFormal.NativeSchedule
