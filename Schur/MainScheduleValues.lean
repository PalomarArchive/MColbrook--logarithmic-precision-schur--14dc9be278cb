module
public import Schur.MainPrecisionSelection
public import Schur.NativeScheduleMagnitude
public import Schur.MagnitudeThresholdExact
public section
namespace SchurFormal.MainVM
open NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

@[expose] noncomputable def scheduleValue (n kd kp:ℕ) (i:Fin 441):ℕ:=
  eval (inputData n kd kp) (table i.val)

theorem scheduleValue_order (n kd kp:ℕ) (hv:Valid n kd kp):
    scheduleValue n kd kp 0=n:=by
  change eval (inputData n kd kp) (table 0)=n
  rw [table_orderExpr]
  exact (order_correct n kd kp hv).1

theorem scheduleValue_deltaExponent (n kd kp:ℕ) (hv:Valid n kd kp):
    scheduleValue n kd kp 1=kd:=by
  change eval (inputData n kd kp) (table 1)=kd
  rw [table_deltaExponentExpr]
  exact (deltaExponent_correct n kd kp hv).1

theorem scheduleValue_failureExponent (n kd kp:ℕ) (hv:Valid n kd kp):
    scheduleValue n kd kp 2=kp:=by
  change eval (inputData n kd kp) (table 2)=kp
  rw [table_failureExponentExpr]
  exact (failureExponent_correct n kd kp hv).1

theorem scheduleValue_ell (n kd kp:ℕ) (hv:Valid n kd kp):
    scheduleValue n kd kp 18=(requestParameters n kd kp).ell:=by
  change eval (inputData n kd kp) (table 18)=(requestParameters n kd kp).ell
  rw [table_ellExpr]
  exact (ell_correct n kd kp hv).1

theorem scheduleValue_amplitude (n kd kp:ℕ) (hv:Valid n kd kp):
    scheduleValue n kd kp 30=Nat.ceil (Real.log (16*(requestParameters n kd kp).VG)/Real.log 2):=by
  change eval (inputData n kd kp) (table 30)=Nat.ceil (Real.log (16*(requestParameters n kd kp).VG)/Real.log 2)
  rw [table_amplitudeExponentExpr]
  exact (amplitudeExponent_correct n kd kp hv).1

theorem scheduleValue_depth (n kd kp:ℕ) (hv:Valid n kd kp):
    scheduleValue n kd kp 80=(requestParameters n kd kp).H:=by
  change eval (inputData n kd kp) (table 80)=(requestParameters n kd kp).H
  rw [table_depthExpr]
  exact (depth_correct n kd kp hv).1

theorem scheduleValue_rounds (n kd kp:ℕ) (hv:Valid n kd kp):
    scheduleValue n kd kp 81=(requestParameters n kd kp).D:=by
  change eval (inputData n kd kp) (table 81)=(requestParameters n kd kp).D
  rw [table_roundsExpr]
  exact (rounds_correct n kd kp hv).1

theorem scheduleValue_gridWord (n kd kp:ℕ) (hv:Valid n kd kp):
    scheduleValue n kd kp 94=(requestParameters n kd kp).mG:=by
  change eval (inputData n kd kp) (table 94)=(requestParameters n kd kp).mG
  rw [table_gridWordExpr]
  exact (gridWord_correct n kd kp hv).1

theorem scheduleValue_word (n kd kp:ℕ) (hv:Valid n kd kp):
    scheduleValue n kd kp 180=(requestParameters n kd kp).mU:=by
  change eval (inputData n kd kp) (table 180)=(requestParameters n kd kp).mU
  rw [table_wordExpr]
  exact (word_correct n kd kp hv).1

theorem scheduleValue_series (n kd kp:ℕ) (hv:Valid n kd kp):
    scheduleValue n kd kp 190=(requestParameters n kd kp).J:=by
  change eval (inputData n kd kp) (table 190)=(requestParameters n kd kp).J
  rw [table_seriesExpr]
  exact (series_correct n kd kp hv).1

theorem scheduleValue_newton (n kd kp:ℕ) (hv:Valid n kd kp):
    scheduleValue n kd kp 200=(requestParameters n kd kp).N:=by
  change eval (inputData n kd kp) (table 200)=(requestParameters n kd kp).N
  rw [table_newtonExpr]
  exact (newton_correct n kd kp hv).1

theorem scheduleValue_precision (n kd kp:ℕ) (hv:Valid n kd kp):
    scheduleValue n kd kp 359=requestedPrecision n kd kp:=by
  change eval (inputData n kd kp) (table 359)=requestedPrecision n kd kp
  rw [table_precisionExpr]
  exact (precision_correct n kd kp hv).1

theorem scheduleValue_magnitudeExponent (n kd kp:ℕ) (hv:Valid n kd kp):
    scheduleValue n kd kp 440=magnitudeExponent (requestParameters n kd kp):=by
  change eval (inputData n kd kp) (table 440)=magnitudeExponent (requestParameters n kd kp)
  rw [table_magnitudeExponentExpr]
  exact (magnitudeExponent_correct n kd kp hv).1

@[expose] noncomputable def gammaExponent (n kd kp:ℕ):ℕ:=
  kd+scheduleValue n kd kp 30

theorem requested_gamma_power (n kd kp:ℕ) (hv:Valid n kd kp):
    (requestParameters n kd kp).gamma=(2:ℝ)^(-(gammaExponent n kd kp:ℤ)):=by
  rw [gammaExponent,scheduleValue_amplitude n kd kp hv]
  change confidenceAmplitude (dyadicValue kd) (requestParameters n kd kp).VG=_
  exact confidenceAmplitude_powerTwo kd _

theorem requested_gamma_reciprocal (n kd kp:ℕ) (hv:Valid n kd kp):
    (requestParameters n kd kp).gamma=1/(2:ℝ)^(gammaExponent n kd kp):=by
  rw [requested_gamma_power n kd kp hv,zpow_neg,zpow_natCast,one_div]

theorem requested_grid_reciprocal (n kd kp:ℕ):
    (requestParameters n kd kp).gridStep=8/(2:ℝ)^((requestParameters n kd kp).H):=by
  change 8*(2:ℝ)^(-((requestParameters n kd kp).H:ℤ))=_
  rw [zpow_neg,zpow_natCast,div_eq_mul_inv]

theorem requested_threshold_power (n kd kp:ℕ) (hv:Valid n kd kp):
    magnitudeR (requestParameters n kd kp)^100/4=
      (2:ℝ)^(100*scheduleValue n kd kp 440-2):=by
  rw [scheduleValue_magnitudeExponent n kd kp hv]
  exact magnitudeThreshold_power _

end SchurFormal.MainVM
