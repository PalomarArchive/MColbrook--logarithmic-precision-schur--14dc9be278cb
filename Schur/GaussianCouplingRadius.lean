module
public import Schur.GaussianRejection

/-! The stronger continuous radial good interval used by the sampler coupling.
Its complement is charged directly, without identifying it with endpoint rejection. -/

public section
namespace SchurFormal.Quantization
open MeasureTheory
set_option autoImplicit false
open scoped ENNReal

@[expose] def continuousRadialBad (a : ℝ) : Set ℝ :=
  {u | u < 3 * a ∨ 1 - 3 * a < u}

theorem continuousRadialBad_measurable (a : ℝ) :
    MeasurableSet (continuousRadialBad a) :=
  measurableSet_lt measurable_id measurable_const |>.union
    (measurableSet_lt measurable_const measurable_id)

theorem continuousRadialBad_measure (a : ℝ) (ha : 0 < a) :
    uniform01 (continuousRadialBad a) ≤ ENNReal.ofReal (6 * a) := by
  have hcover : continuousRadialBad a ∩ Set.Ioo 0 1 ⊆
      Set.Icc 0 (3 * a) ∪ Set.Icc (1 - 3 * a) 1 := by
    intro u hu
    rcases hu.1 with hlo | hhi
    · exact Or.inl ⟨hu.2.1.le, hlo.le⟩
    · exact Or.inr ⟨hhi.le, hu.2.2.le⟩
  rw [uniform01, Measure.restrict_apply (continuousRadialBad_measurable a)]
  calc
    _ ≤ volume (Set.Icc 0 (3 * a) ∪ Set.Icc (1 - 3 * a) 1) := measure_mono hcover
    _ ≤ volume (Set.Icc 0 (3 * a)) + volume (Set.Icc (1 - 3 * a) 1) :=
      measure_union_le _ _
    _ = ENNReal.ofReal (6 * a) := by
      rw [Real.volume_Icc, Real.volume_Icc, sub_zero,
        show 1 - (1 - 3 * a) = 3 * a by ring,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

theorem continuousRadialBad_coordinate_measure (K : ℕ) (i : Fin K)
    (a : ℝ) (ha : 0 < a) :
    (Measure.pi (fun _ : Fin K => uniform01.prod uniform01))
      {u | (u i).1 ∈ continuousRadialBad a} ≤ ENNReal.ofReal (6 * a) := by
  have hm : Measurable (fun u : Fin K → ℝ × ℝ => (u i).1) := by fun_prop
  have hmap := Measure.map_apply (μ := Measure.pi (fun _ : Fin K => uniform01.prod uniform01))
    hm (continuousRadialBad_measurable a)
  rw [uniformPairs_radial] at hmap
  change (Measure.pi (fun _ : Fin K => uniform01.prod uniform01))
    ((fun u : Fin K → ℝ × ℝ => (u i).1) ⁻¹' continuousRadialBad a) ≤ _
  rw [← hmap]
  exact continuousRadialBad_measure a ha

theorem anyContinuousRadialBad_measure (K : ℕ) (a : ℝ) (ha : 0 < a) :
    (Measure.pi (fun _ : Fin K => uniform01.prod uniform01))
      {u | ∃ i, (u i).1 ∈ continuousRadialBad a} ≤
      ENNReal.ofReal (6 * (K : ℝ) * a) := by
  classical
  have heq : {u : Fin K → ℝ × ℝ | ∃ i, (u i).1 ∈ continuousRadialBad a} =
      ⋃ i : Fin K, {u | (u i).1 ∈ continuousRadialBad a} := by ext u; simp
  rw [heq]
  calc
    _ ≤ ∑ i : Fin K,
        (Measure.pi (fun _ : Fin K => uniform01.prod uniform01))
          {u | (u i).1 ∈ continuousRadialBad a} := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin K, ENNReal.ofReal (6 * a) := by
      apply Finset.sum_le_sum
      intro i hi
      exact continuousRadialBad_coordinate_measure K i a ha
    _ = ENNReal.ofReal (6 * (K : ℝ) * a) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      congr 1
      ring

#print axioms continuousRadialBad_measurable
#print axioms continuousRadialBad_measure
#print axioms continuousRadialBad_coordinate_measure
#print axioms anyContinuousRadialBad_measure
end SchurFormal.Quantization
