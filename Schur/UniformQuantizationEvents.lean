module

public import Schur.UniformQuantization

public section

namespace SchurFormal.Quantization

open MeasureTheory

set_option autoImplicit false

theorem quantization_cell_measure_zero {M j : ℕ} (hM : 0 < M) (hj : M ≤ j) :
    uniform01 {u | leftIndex M u = j} = 0 := by
  rw [uniform01, Measure.restrict_apply (quantization_cell_measurable M j)]
  have hempty : {u | leftIndex M u = j} ∩ Set.Ioo 0 1 = ∅ := by
    ext u
    constructor
    · intro hu
      have hlt := leftIndex_lt hM hu.2
      rw [hu.1] at hlt
      exact (not_lt_of_ge hj) hlt
    · simp
  rw [hempty, measure_empty]

theorem quantization_all_cell_measures {M : ℕ} (hM : 0 < M) (j : ℕ) :
    uniform01 {u | leftIndex M u = j} =
      if j < M then ENNReal.ofReal (1 / (M : ℝ)) else 0 := by
  by_cases hj : j < M
  · simpa [hj] using quantization_cell_measure hM hj
  · simpa [hj] using quantization_cell_measure_zero hM (le_of_not_gt hj)

theorem quantization_index_support {M : ℕ} (hM : 0 < M) :
    uniform01 {u | leftIndex M u < M} = 1 := by
  apply le_antisymm
  · calc
      _ ≤ uniform01 Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := uniform01_univ
  · calc
      1 = uniform01 (Set.Ioo 0 1) := by
        rw [uniform01, Measure.restrict_apply measurableSet_Ioo, Set.inter_self,
          Real.volume_Ioo]
        norm_num
      _ ≤ _ := measure_mono (fun u hu => leftIndex_lt hM hu)

theorem quantization_finite_event_measure {M : ℕ} (hM : 0 < M) (s : Finset ℕ)
    (hs : ∀ j ∈ s, j < M) :
    uniform01 {u | leftIndex M u ∈ s} =
      (s.card : ENNReal) * ENNReal.ofReal (1 / (M : ℝ)) := by
  classical
  have hdis : (↑s : Set ℕ).PairwiseDisjoint (fun j => {u | leftIndex M u = j}) := by
    intro a ha b hb hab
    change Disjoint {u | leftIndex M u = a} {u | leftIndex M u = b}
    rw [Set.disjoint_left]
    intro u hua hub
    exact hab (hua.symm.trans hub)
  have hevent : {u | leftIndex M u ∈ s} = ⋃ j ∈ s, {u | leftIndex M u = j} := by
    ext u
    simp
  rw [hevent, measure_biUnion_finset hdis (fun j hj => quantization_cell_measurable M j)]
  calc
    _ = ∑ j ∈ s, ENNReal.ofReal (1 / (M : ℝ)) := by
      apply Finset.sum_congr rfl
      intro j hj
      exact quantization_cell_measure hM (hs j hj)
    _ = _ := by simp [nsmul_eq_mul]

theorem retained_interval {M : ℕ} (hM : 0 < M) {a u : ℝ} (ha : 0 < a)
    (hmesh : 1 / (M : ℝ) ≤ a) (hu : u ∈ Set.Ioo 0 1)
    (hretain : leftEndpoint M u ∈ Set.Icc (2 * a) (1 - 2 * a)) :
    leftEndpoint M u ∈ Set.Icc a (1 - a) ∧ u ∈ Set.Icc a (1 - a) := by
  obtain ⟨hlo, hhi⟩ := leftEndpoint_bounds hM hu.1.le
  constructor <;> constructor <;> linarith [hretain.1, hretain.2]

@[expose] noncomputable def rejection (M : ℕ) (a : ℝ) : Set ℝ :=
  {u | leftEndpoint M u < 2 * a ∨ 1 - 2 * a < leftEndpoint M u}

theorem rejection_measurable (M : ℕ) (a : ℝ) : MeasurableSet (rejection M a) := by
  exact (measurableSet_lt (measurable_leftEndpoint M) measurable_const).union
    (measurableSet_lt measurable_const (measurable_leftEndpoint M))

theorem rejection_measure {M : ℕ} (hM : 0 < M) {a : ℝ} (ha : 0 < a)
    (hmesh : 1 / (M : ℝ) ≤ a) :
    uniform01 (rejection M a) ≤ ENNReal.ofReal (6 * a) := by
  have hcover : rejection M a ∩ Set.Ioo 0 1 ⊆
      Set.Icc 0 (2 * a + 1 / (M : ℝ)) ∪ Set.Icc (1 - 2 * a) 1 := by
    intro u hu
    obtain ⟨hlo, hhi⟩ := leftEndpoint_bounds hM hu.2.1.le
    rcases hu.1 with hlow | hhigh
    · exact Or.inl ⟨hu.2.1.le, by linarith⟩
    · exact Or.inr ⟨by linarith, hu.2.2.le⟩
  rw [uniform01, Measure.restrict_apply (rejection_measurable M a)]
  calc
    _ ≤ volume (Set.Icc 0 (2 * a + 1 / (M : ℝ)) ∪ Set.Icc (1 - 2 * a) 1) :=
      measure_mono hcover
    _ ≤ volume (Set.Icc 0 (2 * a + 1 / (M : ℝ))) + volume (Set.Icc (1 - 2 * a) 1) :=
      measure_union_le _ _
    _ = ENNReal.ofReal (4 * a + 1 / (M : ℝ)) := by
      rw [Real.volume_Icc, Real.volume_Icc, sub_zero,
        show 1 - (1 - 2 * a) = 2 * a by ring,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

end SchurFormal.Quantization
