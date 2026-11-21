module
public import Schur.SourceLocalSplit
public import Schur.MagnitudeSchedule
public import Schur.ParameterMinimumBudgets
public section
namespace SchurFormal.ExplicitSchedule
open SchurFormal.ControlGrowth SchurFormal.PrecisionSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

theorem requested_split_parameter_bounds (n kd kp : ℕ) (hv : Valid n kd kp) :
    let p := requestParameters n kd kp
    0 < p.eta ∧ p.eta ≤ 2 ∧ p.d ≤ 1 ∧ p.epsilon ≤ 1 ∧ 0 < p.s := by
  let p := requestParameters n kd kp
  have hp := valid_parameters_domain n kd kp hv
  have hb : MinimumBudgets p :=
    parameters_minimumBudgets n (dyadicValue kd) (dyadicValue kp) (sqrtUpper64 n)
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hv.1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hv.1
  have hbeta := beta_positive n kd kp
  have hbeta1 : p.beta < 1 := by
    change dyadicValue kp/8 < 1
    have hh := dyadicValue_le_one kp
    linarith
  have ha : 0 < dyadicValue p.H := by unfold dyadicValue; positivity
  have ha1 := dyadicValue_le_one p.H
  have heta : p.eta = dyadicValue p.H*p.beta/(n : ℝ) := by
    change (8*dyadicValue p.H)*p.beta/(8*(n : ℝ)) = _
    field_simp [hn0.ne'] <;> ring
  have heta0 : 0 < p.eta := by rw [heta]; exact div_pos (mul_pos ha hbeta) hn0
  have heta2 : p.eta ≤ 2 := by
    rw [heta]
    apply (div_le_iff₀ hn0).mpr
    have hh := mul_le_mul ha1 hbeta1.le hbeta.le (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith
  have hdelta1 : p.delta ≤ 1 := dyadicValue_le_one kd
  have hD0 : (0 : ℝ) < p.D := Nat.cast_pos.mpr hp.depth_positive
  have hD1 : (1 : ℝ) ≤ p.D := by exact_mod_cast hp.depth_positive
  have hmu1 : p.mu ≤ 1 := by linarith [hb.global_tolerance]
  have hd1 : p.d ≤ 1 :=
    hb.level_sum.trans ((div_le_one hD0).mpr (by linarith))
  have hs := confidenceRange_domain n hv.1 p.beta hbeta hbeta1
  change 0 < p.s ∧ p.s < 1 at hs
  have heps1 : p.epsilon ≤ 1 := by
    change p.s*p.d/64 ≤ 1
    have hh := mul_le_mul hs.2.le hd1 hp.local_positive.le (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith
  exact ⟨heta0,heta2,hd1,heps1,hs.1⟩

theorem requested_split_budgets (n kd kp m b : ℕ)
    (hv : Valid n kd kp) (hm : 1 ≤ m) (hmn : m ≤ n)
    (hb : requestedPrecision n kd kp ≤ b) :
    let p := requestParameters n kd kp
    let q := (2 : ℝ)^20*(n : ℝ)^6*roundingUnit b
    SubdivisionValue.SplitBudgets b n m p.K p.eta p.tau q (magnitudeR p)
      p.VG p.epsilon p.zeta p.s p.d := by
  let p := requestParameters n kd kp
  let q := (2 : ℝ)^20*(n : ℝ)^6*roundingUnit b
  have hp := valid_parameters_domain n kd kp hv
  have hmin : MinimumBudgets p :=
    parameters_minimumBudgets n (dyadicValue kd) (dyadicValue kp) (sqrtUpper64 n)
  have hextra := requested_split_parameter_bounds n kd kp hv
  have hpn : p.n = n := rfl
  have hN : p.N = scalarSignCountN (162/p.eta) (scalarSignCountJ p.K p.tau) := rfl
  have hB : p.B = 162/p.eta := rfl
  have hrows (i : Fin 10) : q ≤ accuracyRow p.toData i := by
    simpa only [q,roundingUnit,hpn] using directPrecision_rows p.toData hp b hb i
  have hu0 : 0 ≤ roundingUnit b := by unfold roundingUnit; positivity
  have hq0 : 0 ≤ q := by dsimp [q]; positivity
  refine {
    hb := (requestedPrecision_ge_two n kd kp).trans hb
    hn := hv.1
    hm := hm
    hmn := hmn
    hK := blockCondition_ge_one n kd kp hv
    heta := hextra.1
    heta2 := hextra.2.1
    htau := hp.projector_positive
    htau1 := projectorError_lt_one n kd kp hv
    hVG := gaussianCutoff_ge_one n hv.1 (dyadicValue kp)
    heps := hp.epsilon_positive.le
    heps1 := hextra.2.2.2.1
    hzeta := hp.sampling_positive.le
    ht := hextra.2.2.2.2
    hd := hp.local_positive.le
    hd1 := hextra.2.2.1
    hepsd := le_rfl
    hkernel := ?_
    hq := hq0
    hqsmall := ?_
    hinverse := ?_
    hstable := ?_
    haccurate := ?_
    hprojector := ?_
    hrank := ?_
    htauRank := hmin.rank_trace
    htauRange := hmin.projector_product
    hzetaRange := hmin.sampling_range
    hqRange := ?_
    hR := magnitudeR_ge_two p
    hKR := magnitudeR_bounds p (3 : Fin 14)
    hBR := magnitudeR_bounds p (4 : Fin 14)
    hVGR := magnitudeR_bounds p (5 : Fin 14) }
  · have hmnR : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg m) hmnR 6) (by positivity)) hu0
  · simpa [accuracyRow,q,hpn] using hrows (0 : Fin 10)
  · simpa [accuracyRow,hB,q,hpn] using hrows (7 : Fin 10)
  · simpa [accuracyRow,hN,hB,q,hpn] using hrows (8 : Fin 10)
  · simpa [accuracyRow,hN,hB,q,hpn] using hrows (9 : Fin 10)
  · simpa [accuracyRow,q,hpn] using hrows (6 : Fin 10)
  · simpa [accuracyRow,q,hpn] using hrows (5 : Fin 10)
  · simpa [accuracyRow,q,hpn] using hrows (2 : Fin 10)

end SchurFormal.ExplicitSchedule
