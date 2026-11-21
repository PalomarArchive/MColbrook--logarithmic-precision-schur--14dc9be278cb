module

public import Schur.GaussianDensity

/-! The exact radial law of the continuous Box--Muller transform. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def unitUniform : Measure ℝ := volume.restrict (Ioo 0 1)

instance unitUniform_isProbability : IsProbabilityMeasure unitUniform where
  measure_univ := by norm_num [unitUniform, Real.volume_Ioo]

@[expose] noncomputable def rayleighMeasure : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity
    (fun r => ENNReal.ofReal (2 * r * Real.exp (-r ^ 2)))

@[expose] noncomputable def unitRadius (u : ℝ) : ℝ := Real.sqrt (-Real.log u)

theorem measurable_unitRadius : Measurable unitRadius := by
  unfold unitRadius
  fun_prop

theorem rayleighMeasure_Iic_nonpos (t : ℝ) (ht : t ≤ 0) :
    rayleighMeasure (Iic t) = 0 := by
  rw [rayleighMeasure, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  have hempty : Iic t ∩ Ioi (0 : ℝ) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro r ⟨hrle, hrpos⟩
    exact (not_lt_of_ge (hrle.trans ht)) hrpos
  rw [hempty]
  simp

theorem rayleighMeasure_Iic_nonneg (t : ℝ) (ht : 0 ≤ t) :
    rayleighMeasure (Iic t) = ENNReal.ofReal (1 - Real.exp (-t ^ 2)) := by
  let f : ℝ → ℝ := fun r => 2 * r * Real.exp (-r ^ 2)
  have hc : Continuous f := by fun_prop
  have hi : IntervalIntegrable f volume 0 t := hc.intervalIntegrable _ _
  have hderiv (r : ℝ) : HasDerivAt (fun x => -Real.exp (-x ^ 2)) (f r) r := by
    dsimp only [f]
    convert (((Real.hasDerivAt_exp (-r ^ 2)).comp r
      (((hasDerivAt_id r).pow 2).neg)).neg) using 1
    · funext x
      simp only [Function.comp_apply, Pi.neg_apply, Pi.pow_apply, id_eq]
    · simp only [id_eq]
      ring
  have hplain : (∫ r in Ioc 0 t, f r) = 1 - Real.exp (-t ^ 2) := by
    rw [← intervalIntegral.integral_of_le ht,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hderiv r) hi]
    simp
    ring
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 t)] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr0 : 0 ≤ r := hr.1.le
    dsimp [f]
    positivity
  rw [rayleighMeasure, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  have hinter : Iic t ∩ Ioi (0 : ℝ) = Ioc 0 t := by
    ext r
    simp [and_comm]
  rw [hinter, ← ofReal_integral_eq_lintegral_ofReal hi.1 hnn, hplain]

theorem unitRadius_le_iff (u t : ℝ) (hu0 : 0 < u) (hu1 : u < 1) (ht : 0 ≤ t) :
    unitRadius u ≤ t ↔ Real.exp (-t ^ 2) ≤ u := by
  have hlog : 0 ≤ -Real.log u := neg_nonneg.mpr (Real.log_nonpos hu0.le hu1.le)
  have hs := Real.sqrt_nonneg (-Real.log u)
  have hsq := Real.sq_sqrt hlog
  unfold unitRadius
  constructor
  · intro h
    have hprod := mul_nonneg (sub_nonneg.mpr h) (add_nonneg ht hs)
    have hbound : -t ^ 2 ≤ Real.log u := by nlinarith
    simpa only [Real.exp_log hu0] using Real.exp_le_exp.mpr hbound
  · intro h
    have hbound : -t ^ 2 ≤ Real.log u :=
      Real.exp_le_exp.mp (by simpa only [Real.exp_log hu0] using h)
    have hle : -Real.log u ≤ t ^ 2 := by linarith
    calc
      _ ≤ Real.sqrt (t ^ 2) := Real.sqrt_le_sqrt hle
      _ = t := Real.sqrt_sq ht

theorem unitRadius_Iic_nonneg (t : ℝ) (ht : 0 ≤ t) :
    (unitUniform.map unitRadius) (Iic t) = ENNReal.ofReal (1 - Real.exp (-t ^ 2)) := by
  rw [Measure.map_apply measurable_unitRadius measurableSet_Iic,
    unitUniform, Measure.restrict_apply (measurableSet_Iic.preimage measurable_unitRadius)]
  have hset : unitRadius ⁻¹' Iic t ∩ Ioo (0 : ℝ) 1 = Ico (Real.exp (-t ^ 2)) 1 := by
    ext u
    constructor
    · rintro ⟨hle, hu0, hu1⟩
      exact ⟨(unitRadius_le_iff u t hu0 hu1 ht).mp hle, hu1⟩
    · rintro ⟨hlower, hu1⟩
      have hu0 : 0 < u := (Real.exp_pos _).trans_le hlower
      exact ⟨(unitRadius_le_iff u t hu0 hu1 ht).mpr hlower, hu0, hu1⟩
  rw [hset, Real.volume_Ico]

theorem unitRadius_Iic_neg (t : ℝ) (ht : t < 0) :
    (unitUniform.map unitRadius) (Iic t) = 0 := by
  rw [Measure.map_apply measurable_unitRadius measurableSet_Iic]
  have hempty : unitRadius ⁻¹' Iic t = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro u hu
    have hs : 0 ≤ unitRadius u := Real.sqrt_nonneg _
    change unitRadius u ≤ t at hu
    linarith
  rw [hempty, measure_empty]

theorem unitUniform_map_unitRadius : unitUniform.map unitRadius = rayleighMeasure := by
  apply Measure.ext_of_Iic
  intro t
  by_cases ht : 0 ≤ t
  · rw [unitRadius_Iic_nonneg t ht, rayleighMeasure_Iic_nonneg t ht]
  · rw [unitRadius_Iic_neg t (lt_of_not_ge ht),
      rayleighMeasure_Iic_nonpos t (le_of_lt (lt_of_not_ge ht))]

#print axioms measurable_unitRadius
#print axioms rayleighMeasure_Iic_nonpos
#print axioms rayleighMeasure_Iic_nonneg
#print axioms unitRadius_le_iff
#print axioms unitRadius_Iic_nonneg
#print axioms unitRadius_Iic_neg
#print axioms unitUniform_map_unitRadius

end SchurFormal.Gaussian
