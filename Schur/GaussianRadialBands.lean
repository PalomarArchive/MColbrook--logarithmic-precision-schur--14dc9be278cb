module

public import Schur.GaussianRadial

public section
namespace SchurFormal.Gaussian
open MeasureTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem complexGaussian_sqNorm_band (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    complexGaussian 0 1 {z | a ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 < b} =
      ENNReal.ofReal (Real.exp (-a) - Real.exp (-b)) := by
  have hm : MeasurableSet {z : ℂ | ‖z‖ ^ 2 < a} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hsubset : {z : ℂ | ‖z‖ ^ 2 < a} ⊆ {z : ℂ | ‖z‖ ^ 2 < b} := by
    intro z hz
    exact lt_of_lt_of_le hz hab
  have hs : {z : ℂ | a ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 < b} =
      {z | ‖z‖ ^ 2 < b} \ {z | ‖z‖ ^ 2 < a} := by
    ext z
    simp [and_comm, not_lt]
  have hnonneg : 0 ≤ 1 - Real.exp (-a) := by
    have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
    linarith
  rw [hs, measure_diff hsubset hm.nullMeasurableSet (measure_ne_top _ _),
    complexGaussian_sqNorm_lt, complexGaussian_sqNorm_lt,
    ← ENNReal.ofReal_sub _ hnonneg]
  congr 1
  ring

theorem complexGaussian_sqNorm_interval_measurable (a b : ℝ) :
    MeasurableSet {z : ℂ | a ≤ ‖z‖ ^ 2 ∧ ‖z‖ ^ 2 < b} := by
  have hf : Measurable (fun z : ℂ => ‖z‖ ^ 2) := by fun_prop
  exact (measurableSet_le measurable_const hf).inter
    (measurableSet_lt hf measurable_const)

end SchurFormal.Gaussian
