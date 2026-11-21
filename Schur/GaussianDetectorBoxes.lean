module

public import Schur.GaussianRadialBands

public section
namespace SchurFormal.Gaussian
open MeasureTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def detectorBox (i : Fin 4) : Set (ℂ × ℂ) :=
  match i.val with
  | 0 => {z | 3 ≤ ‖z‖ ^ 2} ×ˢ Set.univ
  | 1 => {z | 2 ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 < 3} ×ˢ {z | 1 ≤ ‖z‖ ^ 2}
  | 2 => {z | 1 ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 < 2} ×ˢ {z | 2 ≤ ‖z‖ ^ 2}
  | _ => {z | ‖z‖ ^ 2 < 1} ×ˢ {z | 3 ≤ ‖z‖ ^ 2}

theorem detectorBox_measurable (i : Fin 4) : MeasurableSet (detectorBox i) := by
  have hf : Measurable (fun z : ℂ => ‖z‖ ^ 2) := by fun_prop
  fin_cases i
  · exact (measurableSet_le measurable_const hf).prod MeasurableSet.univ
  · exact (complexGaussian_sqNorm_interval_measurable 2 3).prod
      (measurableSet_le measurable_const hf)
  · exact (complexGaussian_sqNorm_interval_measurable 1 2).prod
      (measurableSet_le measurable_const hf)
  · exact (measurableSet_lt hf measurable_const).prod
      (measurableSet_le measurable_const hf)

theorem detectorBoxes_pairwise : Pairwise
    (fun i j : Fin 4 => Disjoint (detectorBox i) (detectorBox j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro z hiz hjz
  fin_cases i <;> fin_cases j <;>
    first
    | exact (hij rfl).elim
    | simp only [detectorBox, Set.mem_prod, Set.mem_setOf_eq, Set.mem_univ, and_true] at hiz hjz
      linarith

theorem detectorBox_subset (i : Fin 4) :
    detectorBox i ⊆ {z | 3 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2} := by
  intro z hz
  fin_cases i <;> simp only [detectorBox, Set.mem_prod, Set.mem_setOf_eq, Set.mem_univ,
    and_true] at hz
  all_goals
    change 3 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2
    nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]

theorem detector_band_tail_measure (a b c : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : 0 < c) :
    ((complexGaussian 0 1).prod (complexGaussian 0 1))
      ({z | a ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 < b} ×ˢ {z | c ≤ ‖z‖ ^ 2}) =
        ENNReal.ofReal ((Real.exp (-a) - Real.exp (-b)) * Real.exp (-c)) := by
  rw [Measure.prod_prod, complexGaussian_sqNorm_band a b ha hab,
    complexGaussian_sqNorm_tail c hc,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]

theorem detectorBox_measure (i : Fin 4) :
    ((complexGaussian 0 1).prod (complexGaussian 0 1)) (detectorBox i) =
      ENNReal.ofReal (if i = 0 then Real.exp (-3) else Real.exp (-3) - Real.exp (-4)) := by
  fin_cases i
  · change ((complexGaussian 0 1).prod (complexGaussian 0 1))
      ({z | 3 ≤ ‖z‖ ^ 2} ×ˢ Set.univ) = ENNReal.ofReal (Real.exp (-3))
    rw [Measure.prod_prod, measure_univ, mul_one, complexGaussian_sqNorm_tail 3 (by norm_num)]
  · change ((complexGaussian 0 1).prod (complexGaussian 0 1))
      ({z | 2 ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 < 3} ×ˢ {z | 1 ≤ ‖z‖ ^ 2}) = _
    rw [detector_band_tail_measure 2 3 1 (by norm_num) (by norm_num) (by norm_num)]
    congr 1
    rw [sub_mul, ← Real.exp_add, ← Real.exp_add]
    norm_num
  · change ((complexGaussian 0 1).prod (complexGaussian 0 1))
      ({z | 1 ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 < 2} ×ˢ {z | 2 ≤ ‖z‖ ^ 2}) = _
    rw [detector_band_tail_measure 1 2 2 (by norm_num) (by norm_num) (by norm_num)]
    congr 1
    rw [sub_mul, ← Real.exp_add, ← Real.exp_add]
    norm_num
  · change ((complexGaussian 0 1).prod (complexGaussian 0 1))
      ({z | ‖z‖ ^ 2 < 1} ×ˢ {z | 3 ≤ ‖z‖ ^ 2}) = _
    rw [Measure.prod_prod, complexGaussian_sqNorm_lt 1,
      complexGaussian_sqNorm_tail 3 (by norm_num),
      ← ENNReal.ofReal_mul (show 0 ≤ 1 - Real.exp (-1) from by
        have h := Real.exp_le_one_iff.mpr (by norm_num : (-1 : ℝ) ≤ 0)
        linarith)]
    congr 1
    rw [sub_mul, one_mul, ← Real.exp_add]
    norm_num

theorem detector_first_column_probability :
    ENNReal.ofReal (Real.exp (-3) * (4 - 3 * Real.exp (-1))) ≤
      ((complexGaussian 0 1).prod (complexGaussian 0 1))
        {z | 3 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2} := by
  have hdis : (↑(Finset.univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint detectorBox := by
    intro i hi j hj hij
    exact detectorBoxes_pairwise hij
  have hsum := measure_biUnion_finset
    (μ := (complexGaussian 0 1).prod (complexGaussian 0 1)) hdis
    (fun i hi => detectorBox_measurable i)
  have hcover : (⋃ i ∈ (Finset.univ : Finset (Fin 4)), detectorBox i) ⊆
      {z | 3 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2} := by
    intro z hz
    obtain ⟨i, hiz⟩ := Set.mem_iUnion.mp hz
    obtain ⟨hi, hiz⟩ := Set.mem_iUnion.mp hiz
    exact detectorBox_subset i hiz
  have hvalues : ∑ i : Fin 4,
      ((complexGaussian 0 1).prod (complexGaussian 0 1)) (detectorBox i) =
        ENNReal.ofReal (Real.exp (-3) * (4 - 3 * Real.exp (-1))) := by
    simp_rw [detectorBox_measure]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi => by
      split_ifs
      · exact (Real.exp_pos _).le
      · exact sub_nonneg.mpr (Real.exp_le_exp.mpr (by norm_num)))]
    rw [Fin.sum_univ_four]
    norm_num only [Fin.zero_eta, ite_true]
    have he : Real.exp (-4) = Real.exp (-3) * Real.exp (-1) := by
      rw [← Real.exp_add]
      norm_num
    congr 1
    norm_num
    rw [he]
    ring
  calc
    _ = ∑ i : Fin 4, ((complexGaussian 0 1).prod (complexGaussian 0 1)) (detectorBox i) :=
      hvalues.symm
    _ = _ := hsum.symm
    _ ≤ _ := measure_mono hcover

end SchurFormal.Gaussian
