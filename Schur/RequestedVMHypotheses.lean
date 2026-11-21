module
public import Schur.RequestedSubdivisionControls
public import Schur.SamplerPrecisionBudget
public section
namespace SchurFormal.ExplicitSchedule
open ControlGrowth PrecisionSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

structure VMNumericalHypotheses (n kd kp m b:ℕ):Prop where
  precision:2≤b
  small:(m:ℝ)*roundingUnit b≤1/128
  decode:2*m+1<2^b
  endpoint:19≤(requestParameters n kd kp).ell
  uniform:(requestParameters n kd kp).ell≤(requestParameters n kd kp).mU
  word:(requestParameters n kd kp).mU≤b
  series:32≤(requestParameters n kd kp).J
  scaled:roundingUnit b*((requestParameters n kd kp).J+1)^2≤1/(2:ℝ)^60

theorem requested_vm_hypotheses (n kd kp m b:ℕ) (hv:Valid n kd kp)
    (hm:1≤m) (hmn:m≤n) (hb:requestedPrecision n kd kp≤b):
    VMNumericalHypotheses n kd kp m b:=by
  let p:=requestParameters n kd kp
  have dom:=valid_parameters_domain n kd kp hv
  have hmin:MinimumBudgets p:=parameters_minimumBudgets n _ _ _
  have hu:0<roundingUnit b:=by unfold roundingUnit;positivity
  have ha:0<dyadicValue p.ell:=by unfold dyadicValue;positivity
  have ha1:dyadicValue p.ell≤1:=dyadicValue_le_one _
  have hz1:p.zeta*dyadicValue p.ell≤1:=by
    have hh:=mul_le_mul hmin.sampling_quarter ha1 ha.le (by norm_num:(0:ℝ)≤1/4)
    linarith
  have hprec:=directPrecision_representation p.toData b hb
  have hscaled:roundingUnit b*((p.J:ℝ)+1)^2≤1/(2:ℝ)^60:=by
    apply samplerPrecision_scaled (roundingUnit b) ((p.ell:ℝ)+1) p.zeta
      (dyadicValue p.ell) p.J hu.le (by have:=Nat.cast_nonneg (α:=ℝ) p.ell;linarith) dom.sampling_positive ha hz1
    exact directPrecision_sampler p.toData dom b hb
  have hrow:=directPrecision_rows p.toData dom b hb (0:Fin 10)
  change (2:ℝ)^20*(n:ℝ)^6*roundingUnit b≤1/4 at hrow
  have hn:(1:ℝ)≤n:=by exact_mod_cast hv.1
  have hmR:(1:ℝ)≤m:=by exact_mod_cast hm
  have hmnR:(m:ℝ)≤n:=by exact_mod_cast hmn
  have hn6:(n:ℝ)≤(n:ℝ)^6:=by
    have hh:=pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1) hn 5
    nlinarith [mul_le_mul_of_nonneg_left hh (by positivity:(0:ℝ)≤n)]
  have hmu:(m:ℝ)*roundingUnit b≤1/128:=by
    have hh:=mul_le_mul_of_nonneg_right (hmnR.trans hn6) hu.le
    norm_num at hrow
    nlinarith
  have hu1:roundingUnit b≤1/128:=by nlinarith
  have hinv:roundingUnit b*(2:ℝ)^b=1:=by
    unfold roundingUnit
    rw [← zpow_natCast,← zpow_add₀ (by norm_num:(2:ℝ)≠0)]
    simp
  have hdecR:((2*m+1:ℕ):ℝ)<(2:ℝ)^b:=by
    have hh:(2*(m:ℝ)+1)*roundingUnit b<1:=by nlinarith
    have he:(2*(m:ℝ)+1)<(2:ℝ)^b:=by nlinarith
    exact_mod_cast he
  have hdecode:2*m+1<2^b:=by exact_mod_cast hdecR
  have hell:19≤p.ell:=by
    change 19≤max 19 _
    exact le_max_left _ _
  have hseries:32≤p.J:=by
    change 32≤32+_
    omega
  have hmesh:dyadicValue p.mU≤p.zeta*dyadicValue p.ell^2/64:=
    samplerUniformCount_mesh p.ell p.zeta dom.sampling_positive
  have hma:dyadicValue p.mU≤dyadicValue p.ell:=by
    have haa:dyadicValue p.ell^2≤dyadicValue p.ell:=by nlinarith
    have hh:=mul_le_mul hmin.sampling_quarter haa (sq_nonneg _) (by norm_num:(0:ℝ)≤1/4)
    nlinarith
  have hem:p.ell≤p.mU:=by
    by_contra hh
    have he:-(p.ell:ℤ) < -(p.mU:ℤ):=by omega
    have hz:=zpow_lt_zpow_right₀ (by norm_num:(1:ℝ)<2) he
    change dyadicValue p.ell<dyadicValue p.mU at hz
    linarith
  have hword:p.mU≤b:=by omega
  exact ⟨hprec.1,hmu,hdecode,hell,hem,hword,hseries,hscaled⟩

end SchurFormal.ExplicitSchedule
