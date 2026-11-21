module
public import Schur.MainScheduleValues
public import Schur.NativeScheduleCircuitGrowth
public import Schur.NativeSelectorMagnitude
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

theorem main_schedule_value_bound (n kd kp:ℕ) (hv:Valid n kd kp) (i:Fin 441):
    scheduleValue n kd kp i≤parameterNaturalBound n kd kp:=by
  let A:Matrix (Fin 0) (Fin 0) ℂ:=0
  let tape:Fin 0→Bool:=Fin.elim0
  obtain ⟨steps,_,result⟩:=parameter_from_initialState n kd kp hv A tape
  have h:=parameter_initial_state_naturals_bound n kd kp hv A tape steps
    (Compiler.tableRegister parameterEvaluator.program 441 parameterEvaluator.tableFits i)
  rw [result.values i] at h
  exact h

theorem main_gamma_power_is_table (n kd kp:ℕ):
    2^(gammaExponent n kd kp)=scheduleValue n kd kp 32:=by
  unfold gammaExponent
  rw [pow_add]
  change 2^kd*2^(eval (inputData n kd kp) (table 30))=
    eval (inputData n kd kp) (table 32)
  rw [table_amplitudeExponentExpr,table_gammaExpr_den]
  rfl

theorem main_grid_power_is_table (n kd kp:ℕ) (hv:Valid n kd kp):
    2^((requestParameters n kd kp).H)=scheduleValue n kd kp 84:=by
  rw [← scheduleValue_depth n kd kp hv]
  change 2^(eval (inputData n kd kp) (table 80))=eval (inputData n kd kp) (table 84)
  rw [table_depthExpr,table_gridStepExpr_den]
  simp [gridStepExpr,FractionExpr.mul,FractionExpr.literal,FractionExpr.natural,FractionExpr.dyadic,eval]

theorem main_word_power_bound (n kd kp:ℕ) (hv:Valid n kd kp):
    2^((requestParameters n kd kp).mU)≤2*parameterNaturalBound n kd kp:=by
  have hs:Expr.Safe (inputData n kd kp) wordExpr:=(word_correct n kd kp hv).2
  change _ ∧ _ ∧ 0<1 ∧ _ ∧ _ at hs
  have hp:=SelectorVM.rationalRoot_power_bound
    (eval (inputData n kd kp) wordArgument.num)
    (eval (inputData n kd kp) wordArgument.den) 1 hs.2.2.2.1 hs.2.2.2.2 (by decide)
  have hw:eval (inputData n kd kp) wordExpr=(requestParameters n kd kp).mU:=
    (word_correct n kd kp hv).1
  change 2^(eval (inputData n kd kp) wordExpr)≤2*eval (inputData n kd kp) wordArgument.num at hp
  rw [hw] at hp
  have hn:eval (inputData n kd kp) wordArgument.num≤parameterNaturalBound n kd kp:=by
    have hb:=main_schedule_value_bound n kd kp hv 178
    change eval (inputData n kd kp) (table 178)≤_ at hb
    rwa [table_wordArgument_num] at hb
  exact hp.trans (Nat.mul_le_mul_left 2 hn)

theorem main_magnitude_power_bound (n kd kp:ℕ) (hv:Valid n kd kp):
    2^(scheduleValue n kd kp 440)≤2*parameterNaturalBound n kd kp:=by
  have hs:Expr.Safe (inputData n kd kp) magnitudeExponentExpr:=
    (magnitudeExponent_correct n kd kp hv).2
  change _ ∧ _ ∧ 0<1 ∧ _ ∧ _ at hs
  have hp:=SelectorVM.rationalRoot_power_bound
    (eval (inputData n kd kp) magnitudeBaseExpr.num)
    (eval (inputData n kd kp) magnitudeBaseExpr.den) 1 hs.2.2.2.1 hs.2.2.2.2 (by decide)
  change 2^(eval (inputData n kd kp) magnitudeExponentExpr)≤2*eval (inputData n kd kp) magnitudeBaseExpr.num at hp
  have hn:eval (inputData n kd kp) magnitudeBaseExpr.num≤parameterNaturalBound n kd kp:=by
    have hb:=main_schedule_value_bound n kd kp hv 437
    change eval (inputData n kd kp) (table 437)≤_ at hb
    rwa [table_magnitudeBaseExpr_num] at hb
  change 2^(eval (inputData n kd kp) (table 440))≤_
  rw [table_magnitudeExponentExpr]
  exact hp.trans (Nat.mul_le_mul_left 2 hn)

theorem main_gamma_power_bound (n kd kp:ℕ) (hv:Valid n kd kp):
    2^(gammaExponent n kd kp)≤parameterNaturalBound n kd kp:=by
  rw [main_gamma_power_is_table]
  exact main_schedule_value_bound n kd kp hv 32

theorem main_grid_power_bound (n kd kp:ℕ) (hv:Valid n kd kp):
    2^((requestParameters n kd kp).H)≤parameterNaturalBound n kd kp:=by
  rw [main_grid_power_is_table n kd kp hv]
  exact main_schedule_value_bound n kd kp hv 84

end SchurFormal.MainVM
