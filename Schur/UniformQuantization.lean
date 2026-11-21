module

public import Schur.GaussianDensity
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Tactic.FunProp

public section

namespace SchurFormal.Quantization

open MeasureTheory

set_option autoImplicit false

@[expose] noncomputable def uniform01 : Measure ℝ := volume.restrict (Set.Ioo 0 1)

@[expose] noncomputable def leftIndex (M : ℕ) (u : ℝ) : ℕ := Nat.floor ((M : ℝ) * u)

@[expose] noncomputable def leftEndpoint (M : ℕ) (u : ℝ) : ℝ := (leftIndex M u : ℝ) / M

theorem uniform01_univ : uniform01 Set.univ = 1 := by
  simp [uniform01, Real.volume_Ioo]

theorem measurable_leftIndex (M : ℕ) : Measurable (leftIndex M) := by
  unfold leftIndex
  fun_prop

theorem measurable_leftEndpoint (M : ℕ) : Measurable (leftEndpoint M) := by
  have hcast : Measurable (fun j : ℕ => (j : ℝ)) := measurable_of_countable _
  exact (hcast.comp (measurable_leftIndex M)).div_const _

theorem leftIndex_lt {M : ℕ} (hM : 0 < M) {u : ℝ} (hu : u ∈ Set.Ioo 0 1) :
    leftIndex M u < M := by
  have hMR : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hf := Nat.floor_le (mul_nonneg hMR.le hu.1.le)
  have hprod : (M : ℝ) * u < M := by nlinarith [hu.2]
  have hreal : (leftIndex M u : ℝ) < M := hf.trans_lt hprod
  exact_mod_cast hreal

theorem leftEndpoint_bounds {M : ℕ} (hM : 0 < M) {u : ℝ} (hu : 0 ≤ u) :
    leftEndpoint M u ≤ u ∧ u < leftEndpoint M u + 1 / (M : ℝ) := by
  have hMR : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hf := Nat.floor_le (mul_nonneg hMR.le hu)
  have hg := Nat.lt_floor_add_one ((M : ℝ) * u)
  constructor
  · unfold leftEndpoint leftIndex
    exact (div_le_iff₀ hMR).mpr (by simpa [mul_comm] using hf)
  · have hupper : u < ((leftIndex M u : ℝ) + 1) / M :=
      (lt_div_iff₀ hMR).mpr (by simpa [leftIndex, mul_comm] using hg)
    simpa [leftEndpoint, add_div] using hupper

theorem leftEndpoint_mesh {M : ℕ} (hM : 0 < M) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u - leftEndpoint M u ∧ u - leftEndpoint M u < 1 / (M : ℝ) := by
  obtain ⟨hlo, hhi⟩ := leftEndpoint_bounds hM hu
  constructor <;> linarith

theorem quantization_cell_measurable (M j : ℕ) : MeasurableSet {u | leftIndex M u = j} := by
  exact (measurableSet_singleton j).preimage (measurable_leftIndex M)

theorem quantization_cell_lower {M j : ℕ} (hM : 0 < M) (hj : j < M) :
    Set.Ioo ((j : ℝ) / M) (((j : ℝ) + 1) / M) ⊆
      {u | leftIndex M u = j} ∩ Set.Ioo 0 1 := by
  intro u hu
  have hMR : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hu0 : 0 < u := (div_nonneg (Nat.cast_nonneg j) hMR.le).trans_lt hu.1
  have hjR : (j : ℝ) + 1 ≤ M := by exact_mod_cast (Nat.succ_le_of_lt hj)
  have hu1 : u < 1 := hu.2.trans_le ((div_le_one hMR).mpr hjR)
  refine ⟨?_, hu0, hu1⟩
  unfold leftIndex
  apply (Nat.floor_eq_iff (mul_nonneg hMR.le hu0.le)).mpr
  have hlo := (div_lt_iff₀ hMR).mp hu.1
  have hhi := (lt_div_iff₀ hMR).mp hu.2
  constructor <;> nlinarith

theorem quantization_cell_upper {M j : ℕ} (hM : 0 < M) :
    {u | leftIndex M u = j} ∩ Set.Ioo 0 1 ⊆
      Set.Icc ((j : ℝ) / M) (((j : ℝ) + 1) / M) := by
  intro u hu
  have hMR : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hf := Nat.floor_le (mul_nonneg hMR.le hu.2.1.le)
  have hg := Nat.lt_floor_add_one ((M : ℝ) * u)
  have hi : Nat.floor ((M : ℝ) * u) = j := hu.1
  rw [hi] at hf hg
  constructor
  · exact (div_le_iff₀ hMR).mpr (by nlinarith)
  · exact (le_div_iff₀ hMR).mpr (by nlinarith)

theorem quantization_cell_measure {M j : ℕ} (hM : 0 < M) (hj : j < M) :
    uniform01 {u | leftIndex M u = j} = ENNReal.ofReal (1 / (M : ℝ)) := by
  have hwidth : ((j : ℝ) + 1) / M - (j : ℝ) / M = 1 / (M : ℝ) := by ring
  rw [uniform01, Measure.restrict_apply (quantization_cell_measurable M j)]
  apply le_antisymm
  · calc
      _ ≤ volume (Set.Icc ((j : ℝ) / M) (((j : ℝ) + 1) / M)) :=
        measure_mono (quantization_cell_upper hM)
      _ = _ := by rw [Real.volume_Icc, hwidth]
  · calc
      _ = volume (Set.Ioo ((j : ℝ) / M) (((j : ℝ) + 1) / M)) := by
        rw [Real.volume_Ioo, hwidth]
      _ ≤ _ := measure_mono (quantization_cell_lower hM hj)

end SchurFormal.Quantization
