module

public import Schur.GaussianRadius

/-! The centred uniform angle in the continuous Box--Muller transform. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def unitAngle (u : ℝ) : ℝ := 2 * Real.pi * u - Real.pi

@[expose] noncomputable def angleMeasure : Measure ℝ :=
  (volume.restrict (Ioo (-Real.pi) Real.pi)).withDensity
    (fun _ => ENNReal.ofReal ((2 * Real.pi)⁻¹))

theorem measurable_unitAngle : Measurable unitAngle := by
  unfold unitAngle
  fun_prop

theorem unitUniform_map_unitAngle : unitUniform.map unitAngle = angleMeasure := by
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply measurable_unitAngle measurableSet_Iic,
    unitUniform, Measure.restrict_apply (measurableSet_Iic.preimage measurable_unitAngle),
    angleMeasure, withDensity_const, Measure.smul_apply,
    Measure.restrict_apply measurableSet_Iic]
  have hpi : 0 < 2 * Real.pi := by positivity
  by_cases hlo : t ≤ -Real.pi
  · have hleft : unitAngle ⁻¹' Iic t ∩ Ioo (0 : ℝ) 1 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro u ⟨huangle, hu0, _⟩
      change 2 * Real.pi * u - Real.pi ≤ t at huangle
      have hpos : 0 < 2 * Real.pi * u := mul_pos hpi hu0
      linarith
    have hright : Iic t ∩ Ioo (-Real.pi) Real.pi = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro u ⟨huangle, hu0, _⟩
      change u ≤ t at huangle
      linarith
    rw [hleft, hright]
    simp
  · by_cases hhi : Real.pi ≤ t
    · have hleft : unitAngle ⁻¹' Iic t ∩ Ioo (0 : ℝ) 1 = Ioo 0 1 := by
        ext u
        constructor
        · exact fun h => h.2
        · intro hu
          refine ⟨?_, hu⟩
          change 2 * Real.pi * u - Real.pi ≤ t
          have hpos : 0 < 2 * Real.pi * (1 - u) := mul_pos hpi (sub_pos.mpr hu.2)
          nlinarith
      have hright : Iic t ∩ Ioo (-Real.pi) Real.pi = Ioo (-Real.pi) Real.pi := by
        ext u
        constructor
        · exact fun h => h.2
        · intro hu
          exact ⟨hu.2.le.trans hhi, hu⟩
      rw [hleft, hright, Real.volume_Ioo, Real.volume_Ioo, smul_eq_mul,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
      ring
    · have htlo : -Real.pi < t := lt_of_not_ge hlo
      have hthi : t < Real.pi := lt_of_not_ge hhi
      let w := (t + Real.pi) / (2 * Real.pi)
      have hw1 : w < 1 := (div_lt_one hpi).mpr (by linarith)
      have hrel (u : ℝ) : unitAngle u ≤ t ↔ u ≤ w := by
        dsimp [unitAngle, w]
        rw [le_div_iff₀ hpi]
        constructor <;> intro h <;> nlinarith
      have hleft : unitAngle ⁻¹' Iic t ∩ Ioo (0 : ℝ) 1 = Ioc 0 w := by
        ext u
        constructor
        · rintro ⟨huangle, hu0, _⟩
          exact ⟨hu0, (hrel u).mp huangle⟩
        · rintro ⟨hu0, huw⟩
          exact ⟨(hrel u).mpr huw, hu0, huw.trans_lt hw1⟩
      have hright : Iic t ∩ Ioo (-Real.pi) Real.pi = Ioc (-Real.pi) t := by
        ext u
        constructor
        · rintro ⟨huangle, hu0, _⟩
          exact ⟨hu0, huangle⟩
        · rintro ⟨hu0, hut⟩
          exact ⟨hut, hu0, hut.trans_lt hthi⟩
      rw [hleft, hright, Real.volume_Ioc, Real.volume_Ioc, smul_eq_mul,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [w]
      ring

#print axioms measurable_unitAngle
#print axioms unitUniform_map_unitAngle

end SchurFormal.Gaussian
