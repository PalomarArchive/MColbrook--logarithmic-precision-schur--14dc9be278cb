module
public import Schur.MainNativeEnvelope
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2500000

theorem main_grid_word_power_bound (n kd kp:ℕ) (hv:Valid n kd kp):
    2^((requestParameters n kd kp).mG)≤2*parameterNaturalBound n kd kp:=by
  have hs:Expr.Safe (inputData n kd kp) gridWordExpr:=(gridWord_correct n kd kp hv).2
  change _ ∧ _ ∧ 0<1 ∧ _ ∧ _ at hs
  have hp:=SelectorVM.rationalRoot_power_bound
    (eval (inputData n kd kp) gridWordArgument.num)
    (eval (inputData n kd kp) gridWordArgument.den) 1 hs.2.2.2.1 hs.2.2.2.2 (by decide)
  have hw:eval (inputData n kd kp) gridWordExpr=(requestParameters n kd kp).mG:=
    (gridWord_correct n kd kp hv).1
  change 2^(eval (inputData n kd kp) gridWordExpr)≤2*eval (inputData n kd kp) gridWordArgument.num at hp
  rw [hw] at hp
  have hn:eval (inputData n kd kp) gridWordArgument.num≤parameterNaturalBound n kd kp:=by
    have hb:=main_schedule_value_bound n kd kp hv 93
    change eval (inputData n kd kp) (table 93)≤_ at hb
    rwa [table_gridWordArgument_num] at hb
  exact hp.trans (Nat.mul_le_mul_left 2 hn)

theorem main_envelope_grid_word_power (n kd kp:ℕ) (hv:Valid n kd kp):
    2^((requestParameters n kd kp).mG)≤mainNativeEnvelope n kd kp:=by
  let B:=mainEnvelopeBase n kd kp
  have hparam:parameterNaturalBound n kd kp≤B:=(main_envelope_base_bounds n kd kp).2.1
  have hB:2≤B:=by have:=(main_envelope_base_bounds n kd kp).1;omega
  have hh:2*B≤B^2:=by rw [pow_two];exact Nat.mul_le_mul_right B hB
  exact ((main_grid_word_power_bound n kd kp hv).trans
    ((Nat.mul_le_mul_left 2 hparam).trans hh)).trans
    (main_envelope_power_bound n kd kp 2 (by decide))

end SchurFormal.MainVM
