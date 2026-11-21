module

public import Schur.GaussianBoxMuller

/-! Exact squared-radius probabilities for the actual complex Gaussian law. -/

public section

open MeasureTheory ProbabilityTheory Set

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

theorem measurable_boxMuller : Measurable boxMuller := by
  unfold boxMuller unitRadius
  fun_prop

theorem unitUniform_prod_fst :
    (unitUniform.prod unitUniform).map Prod.fst = unitUniform := by
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply measurable_fst hs]
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (univ : Set ℝ) := by
    ext p
    simp
  rw [hpre, Measure.prod_prod, measure_univ, mul_one]

theorem complexGaussian_norm_sq_map :
    (complexGaussian 0 1).map (fun z : ℂ => ‖z‖ ^ 2) =
      unitUniform.map (fun u => unitRadius u ^ 2) := by
  have hs : Measurable (fun z : ℂ => ‖z‖ ^ 2) := by fun_prop
  have hr : Measurable (fun u => unitRadius u ^ 2) := by
    unfold unitRadius
    fun_prop
  calc
    _ = ((unitUniform.prod unitUniform).map boxMuller).map (fun z : ℂ => ‖z‖ ^ 2) := by
      rw [boxMuller_law]
    _ = (unitUniform.prod unitUniform).map (fun p => unitRadius p.1 ^ 2) := by
      rw [Measure.map_map hs measurable_boxMuller]
      congr 1
      funext p
      exact congrArg (fun r : ℝ => r ^ 2) (boxMuller_norm p)
    _ = ((unitUniform.prod unitUniform).map Prod.fst).map (fun u => unitRadius u ^ 2) := by
      rw [Measure.map_map hr measurable_fst]
      rfl
    _ = _ := by rw [unitUniform_prod_fst]

theorem unitRadius_sq_ge_iff (u t : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    t ≤ unitRadius u ^ 2 ↔ u ≤ Real.exp (-t) := by
  rw [unitRadius, Real.sq_sqrt (neg_nonneg.mpr (Real.log_nonpos hu0.le hu1.le))]
  constructor
  · intro h
    have hbound : Real.log u ≤ -t := by linarith
    simpa only [Real.exp_log hu0] using Real.exp_le_exp.mpr hbound
  · intro h
    have hbound : Real.log u ≤ -t :=
      Real.exp_le_exp.mp (by simpa only [Real.exp_log hu0] using h)
    linarith

theorem complexGaussian_sqNorm_tail (t : ℝ) (ht : 0 < t) :
    complexGaussian 0 1 {z | t ≤ ‖z‖ ^ 2} = ENNReal.ofReal (Real.exp (-t)) := by
  have hs : Measurable (fun z : ℂ => ‖z‖ ^ 2) := by fun_prop
  have hr : Measurable (fun u => unitRadius u ^ 2) := by
    unfold unitRadius
    fun_prop
  have hlt : Real.exp (-t) < 1 := by
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (neg_lt_zero.mpr ht)
  calc
    _ = ((complexGaussian 0 1).map (fun z : ℂ => ‖z‖ ^ 2)) (Ici t) :=
      (Measure.map_apply hs measurableSet_Ici).symm
    _ = (unitUniform.map (fun u => unitRadius u ^ 2)) (Ici t) := by
      rw [complexGaussian_norm_sq_map]
    _ = ENNReal.ofReal (Real.exp (-t)) := by
      rw [Measure.map_apply hr measurableSet_Ici, unitUniform,
        Measure.restrict_apply (measurableSet_Ici.preimage hr)]
      have hset : {u : ℝ | t ≤ unitRadius u ^ 2} ∩ Ioo 0 1 = Ioc 0 (Real.exp (-t)) := by
        ext u
        constructor
        · rintro ⟨hu, hu0, hu1⟩
          exact ⟨hu0, (unitRadius_sq_ge_iff u t hu0 hu1).mp hu⟩
        · rintro ⟨hu0, huupper⟩
          have hu1 : u < 1 := huupper.trans_lt hlt
          exact ⟨(unitRadius_sq_ge_iff u t hu0 hu1).mpr huupper, hu0, hu1⟩
      change volume ({u : ℝ | t ≤ unitRadius u ^ 2} ∩ Ioo 0 1) = _
      rw [hset, Real.volume_Ioc]
      simp

theorem complexGaussian_sqNorm_lt (t : ℝ) :
    complexGaussian 0 1 {z | ‖z‖ ^ 2 < t} =
      ENNReal.ofReal (1 - Real.exp (-t)) := by
  have hs : Measurable (fun z : ℂ => ‖z‖ ^ 2) := by fun_prop
  have hr : Measurable (fun u => unitRadius u ^ 2) := by
    unfold unitRadius
    fun_prop
  calc
    _ = ((complexGaussian 0 1).map (fun z : ℂ => ‖z‖ ^ 2)) (Iio t) :=
      (Measure.map_apply hs measurableSet_Iio).symm
    _ = (unitUniform.map (fun u => unitRadius u ^ 2)) (Iio t) := by
      rw [complexGaussian_norm_sq_map]
    _ = ENNReal.ofReal (1 - Real.exp (-t)) := by
      rw [Measure.map_apply hr measurableSet_Iio, unitUniform,
        Measure.restrict_apply (measurableSet_Iio.preimage hr)]
      have hset : {u : ℝ | unitRadius u ^ 2 < t} ∩ Ioo 0 1 = Ioo (Real.exp (-t)) 1 := by
        ext u
        constructor
        · rintro ⟨hu, hu0, hu1⟩
          have hiff : unitRadius u ^ 2 < t ↔ Real.exp (-t) < u := by
            simpa only [not_le] using not_congr (unitRadius_sq_ge_iff u t hu0 hu1)
          exact ⟨hiff.mp hu, hu1⟩
        · rintro ⟨hlower, hu1⟩
          have hu0 : 0 < u := (Real.exp_pos _).trans hlower
          have hiff : unitRadius u ^ 2 < t ↔ Real.exp (-t) < u := by
            simpa only [not_le] using not_congr (unitRadius_sq_ge_iff u t hu0 hu1)
          exact ⟨hiff.mpr hlower, hu0, hu1⟩
      change volume ({u : ℝ | unitRadius u ^ 2 < t} ∩ Ioo 0 1) = _
      rw [hset, Real.volume_Ioo]

#print axioms measurable_boxMuller
#print axioms unitUniform_prod_fst
#print axioms complexGaussian_norm_sq_map
#print axioms unitRadius_sq_ge_iff
#print axioms complexGaussian_sqNorm_tail
#print axioms complexGaussian_sqNorm_lt

end SchurFormal.Gaussian
