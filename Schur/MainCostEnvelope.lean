module
public import Schur.MainFormationPreparation
public import Schur.NativeScheduleCircuitProgramCost
public import Schur.ScheduleCost
public import Schur.NaturalWordBounds
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeControl.Compiler NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth NaturalWordBounds
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 65536

theorem main_gamma_exponent_linear:LinearBound gammaExponent:=by
  obtain ⟨a,ha⟩:=parameterNaturalBound_exponential
  refine ⟨a,fun n kd kp hv=>?_⟩
  have bound:=ha n kd kp hv
  rw [abs_of_nonneg (Nat.cast_nonneg _)] at bound
  have hh:((2^(gammaExponent n kd kp):ℕ):ℝ)≤(2:ℝ)^(a*inputScale n kd kp):=
    (Nat.cast_le.mpr (main_gamma_power_bound n kd kp hv)).trans bound
  rw [Nat.cast_pow,Nat.cast_ofNat] at hh
  exact (pow_right_strictMono₀ (by norm_num:(1:ℝ)<2)).le_iff_le.mp hh

theorem main_threshold_exponent_linear:LinearBound thresholdExponent:=by
  obtain ⟨a,ha⟩:=magnitudeExponent_linear
  refine ⟨100*a,fun n kd kp hv=>?_⟩
  have value:=scheduleValue_magnitudeExponent n kd kp hv
  have hh:=Nat.mul_le_mul_left 100 (ha n kd kp hv)
  change 100*scheduleValue n kd kp 440-2≤_
  rw [value]
  exact (Nat.sub_le _ _).trans (by simpa only [Nat.mul_assoc] using hh)

@[expose] noncomputable def mainScalarCost (n kd kp:ℕ):ℕ:=
  parameterPlan.cost (initialTable n kd kp)+3*gammaExponent n kd kp+
    3*(requestParameters n kd kp).H+3*thresholdExponent n kd kp+
    33*(requestParameters n kd kp).J+
    1024*((requestParameters n kd kp).mU+(requestParameters n kd kp).J+1)+
    10*(requestParameters n kd kp).mG+2048

@[expose] noncomputable def mainIterationCost (n kd kp:ℕ):ℕ:=
  (requestParameters n kd kp).N+(requestParameters n kd kp).J+
    (requestParameters n kd kp).mU+inputScale n kd kp+1

@[expose] noncomputable def mainWorkCap (n kd kp:ℕ):ℕ:=
  (n+1)^3*(mainScalarCost n kd kp+
    2^60*((requestParameters n kd kp).D+1)*mainIterationCost n kd kp)

@[expose] noncomputable def mainWordCap (n kd kp:ℕ):ℕ:=
  max (requestedPrecision n kd kp) (mainNativeEnvelope n kd kp^(2^256)).bits.length

theorem main_scalar_cost_linear:LinearBound mainScalarCost:=
  linear_add (linear_add (linear_add (linear_add (linear_add (linear_add
    (linear_add parameterPlan_cost_linear (linear_mul_const main_gamma_exponent_linear 3))
      (linear_mul_const gridDepth_linear 3)) (linear_mul_const main_threshold_exponent_linear 3))
      (linear_mul_const samplerSeries_linear 33))
      (linear_mul_const (linear_add (linear_add samplerWord_linear samplerSeries_linear)
        (linear_const 1)) 1024)) (linear_mul_const gridWord_linear 10)) (linear_const 2048)

theorem main_iteration_cost_linear:LinearBound mainIterationCost:=
  linear_add (linear_add (linear_add (linear_add NewtonCount_linear samplerSeries_linear)
    samplerWord_linear) ⟨1,fun _ _ _ _=>by simp only [one_mul,le_refl]⟩) (linear_const 1)

theorem main_word_cap_linear:LinearBound mainWordCap:=
  linear_max requestedPrecision_linear (main_envelope_bitLength_linear (2^256))

theorem main_native_bit_length_bound (n kd kp value:ℕ)
    (hvalue:value≤mainNativeEnvelope n kd kp^(2^256)):
    value.bits.length≤mainWordCap n kd kp:=by
  have hv:value<2^((mainNativeEnvelope n kd kp^(2^256)).bits.length):=
    hvalue.trans_lt (lt_pow2_bits_length _)
  exact (bits_length_le_of_lt_pow2 _ _ hv).trans (le_max_right _ _)

theorem main_work_cap_quadratic:
    ∃C:ℝ,0<C ∧ ∀n kd kp,Valid n kd kp →
      (mainWorkCap n kd kp:ℝ)≤C*(n:ℝ)^3*(inputScale n kd kp:ℝ)^2:=by
  obtain ⟨a,ha⟩:=main_scalar_cost_linear
  obtain ⟨d,hd⟩:=linear_add subdivisionDepth_linear (linear_const 1)
  obtain ⟨c,hc⟩:=main_iteration_cost_linear
  refine ⟨8*((a:ℝ)+(2:ℝ)^60*d*c)+1,by positivity,?_⟩
  intro n kd kp hv
  let S:ℝ:=inputScale n kd kp
  have hn:(1:ℝ)≤n:=by exact_mod_cast hv.1
  have hS:(1:ℝ)≤S:=by
    dsimp only [S]
    exact_mod_cast inputScale_pos n kd kp
  have hna:(n:ℝ)+1≤2*(n:ℝ):=by linarith
  have hb0:0≤mainScalarCost n kd kp+(2:ℝ)^60*((requestParameters n kd kp).D+1)*
      mainIterationCost n kd kp:=by positivity
  have hscalar:(mainScalarCost n kd kp:ℝ)≤a*S:=by
    dsimp only [S]
    exact_mod_cast ha n kd kp hv
  have hdepth:((requestParameters n kd kp).D:ℝ)+1≤d*S:=by
    dsimp only [S]
    exact_mod_cast hd n kd kp hv
  have hiter:(mainIterationCost n kd kp:ℝ)≤c*S:=by
    dsimp only [S]
    exact_mod_cast hc n kd kp hv
  have hscalar2:(mainScalarCost n kd kp:ℝ)≤a*S^2:=by
    exact hscalar.trans (by nlinarith [mul_nonneg (Nat.cast_nonneg a) (sub_nonneg.mpr hS)])
  have hterm:(2:ℝ)^60*((requestParameters n kd kp).D+1)*mainIterationCost n kd kp≤
      (2:ℝ)^60*(d*S)*(c*S):=by gcongr
  have hsum:(mainScalarCost n kd kp:ℝ)+(2:ℝ)^60*((requestParameters n kd kp).D+1)*
      mainIterationCost n kd kp≤((a:ℝ)+(2:ℝ)^60*d*c)*S^2:=by nlinarith
  calc
    (mainWorkCap n kd kp:ℝ)=((n:ℝ)+1)^3*((mainScalarCost n kd kp:ℝ)+
      (2:ℝ)^60*((requestParameters n kd kp).D+1)*mainIterationCost n kd kp):=by
        simp only [mainWorkCap,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
    _≤(2*(n:ℝ))^3*(((a:ℝ)+(2:ℝ)^60*d*c)*S^2):=by gcongr
    _≤(8*((a:ℝ)+(2:ℝ)^60*d*c)+1)*(n:ℝ)^3*S^2:=by
      nlinarith [mul_nonneg (by positivity:(0:ℝ)≤(n:ℝ)^3) (sq_nonneg S)]

end SchurFormal.MainVM
