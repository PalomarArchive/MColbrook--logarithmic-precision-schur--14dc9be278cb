module
public import Schur.RequestSplitBudgets
public section
namespace SchurFormal.ExplicitSchedule
open ControlGrowth PrecisionSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

structure GlobalGeometry (p : Parameters) (q : ℝ) : Prop where
  rounds : p.D = 2*p.H
  grid_step : p.gridStep = 8*dyadicValue p.H
  grid_gap : p.gridStep ≤ p.g0/4
  margin_gap : p.eta ≤ p.g0/(64*(p.n : ℝ))
  level_sum : (p.D : ℝ)*p.d ≤ p.mu
  global_tolerance : p.mu ≤ p.delta/12
  global_gap : p.mu ≤ p.g0/(32*p.sigma*p.K0)
  global_margin : p.mu ≤ p.eta/(4*p.K0)
  level_margin : p.d ≤ p.eta/(16*(p.n : ℝ)*p.K)
  local_rounding : q ≤ p.d/(128*p.sigma)
  total_rounding : (p.D : ℝ)*q ≤ p.delta/1024
  sigma_lower : Real.sqrt (p.n : ℝ) ≤ p.sigma

theorem requested_global_geometry (n kd kp b : ℕ) (hv : Valid n kd kp)
    (hb : requestedPrecision n kd kp ≤ b) :
    let p := requestParameters n kd kp
    let q := (2 : ℝ)^20*(n : ℝ)^6*roundingUnit b
    GlobalGeometry p q := by
  let p := requestParameters n kd kp
  let q := (2 : ℝ)^20*(n : ℝ)^6*roundingUnit b
  have hp := valid_parameters_domain n kd kp hv
  have hm : MinimumBudgets p := parameters_minimumBudgets n _ _ _
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hv.1
  have hD : (0 : ℝ) < p.D := Nat.cast_pos.mpr hp.depth_positive
  have hpn : p.n = n := rfl
  have hr := gap_positive n kd kp
  have hg0 : 0 < p.g0 := by change 0 < p.r/2; positivity
  have hstep : p.gridStep ≤ p.g0/4 := gridStep_budget p.r hr
  have hbeta : p.beta ≤ 1/2 := by
    change dyadicValue kp/8 ≤ 1/2
    have h := dyadicValue_le_one kp
    linarith
  have hstep0 : 0 ≤ p.gridStep := by
    change 0 ≤ 8*dyadicValue p.H
    unfold dyadicValue
    positivity
  have heta : p.eta ≤ p.g0/(64*(n : ℝ)) := by
    change p.gridStep*p.beta/(8*(n : ℝ)) ≤ _
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have hh := mul_le_mul hstep hbeta (by change 0 ≤ dyadicValue kp/8; unfold dyadicValue; positivity) (by positivity)
    nlinarith
  have hrows (i : Fin 10) : q ≤ accuracyRow p.toData i := by
    simpa only [q,roundingUnit,hpn] using directPrecision_rows p.toData hp b hb i
  have hlocal : q ≤ p.d/(128*p.sigma) := by
    simpa [accuracyRow] using hrows (3 : Fin 10)
  have htotal : (p.D : ℝ)*q ≤ p.delta/1024 := by
    have hh : q ≤ p.delta/(1024*(p.D : ℝ)) := by
      simpa [accuracyRow] using hrows (4 : Fin 10)
    have hh' := (le_div_iff₀ (by positivity : (0 : ℝ) < 1024*(p.D : ℝ))).mp hh
    linarith
  refine ⟨rfl,rfl,hstep,?_,?_,hm.global_tolerance,hm.global_gap,
    hm.global_margin,hm.level_margin,hlocal,htotal,?_⟩
  · change p.eta ≤ p.g0/(64*(p.n : ℝ))
    rw [hpn]
    exact heta
  · have hh := (le_div_iff₀ hD).mp hm.level_sum
    simpa only [mul_comm] using hh
  · exact sqrtUpper64_lower n

end SchurFormal.ExplicitSchedule
