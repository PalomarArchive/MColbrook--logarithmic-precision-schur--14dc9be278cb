module
public import Schur.RequestedVMHypotheses
public section
namespace SchurFormal.ExplicitSchedule
open ControlGrowth PrecisionSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

theorem requested_formation_order (n kd kp b:ℕ) (hv:Valid n kd kp)
    (hb:requestedPrecision n kd kp≤b):
    (n:ℝ)^2*roundingUnit b≤1/4:=by
  have h:=directPrecision_rows (requestParameters n kd kp).toData
    (valid_parameters_domain n kd kp hv) b hb (0:Fin 10)
  change (2:ℝ)^20*(n:ℝ)^6*roundingUnit b≤1/4 at h
  have hn:(1:ℝ)≤n:=by exact_mod_cast hv.1
  have hp:1≤(n:ℝ)^4:=one_le_pow₀ hn
  have hpow:(n:ℝ)^2≤(n:ℝ)^6:=by nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg (n:ℝ))]
  have hu:0≤roundingUnit b:=by unfold roundingUnit;positivity
  have hh:=mul_le_mul_of_nonneg_right hpow hu
  norm_num at h
  nlinarith

theorem requested_grid_representation (n kd kp b:ℕ) (hb:requestedPrecision n kd kp≤b):
    (requestParameters n kd kp).H+(requestParameters n kd kp).mG+4≤b:=
  (directPrecision_representation (requestParameters n kd kp).toData b hb).2.2.2

end SchurFormal.ExplicitSchedule
