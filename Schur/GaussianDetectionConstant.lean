module

public import Schur.GaussianRadial
public import Mathlib.Analysis.Complex.ExponentialBounds

public section
namespace SchurFormal.Gaussian
set_option autoImplicit false

theorem detector_exp_one_bounds :
    (8 / 3 : ℝ) < Real.exp 1 ∧ Real.exp 1 < (11 / 4 : ℝ) := by
  constructor
  · linarith [Real.exp_one_gt_d9]
  · linarith [Real.exp_one_lt_d9]

theorem detector_exp_half_lower : (79 / 48 : ℝ) < Real.exp (1 / 2) := by
  have he : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  have hp := Real.exp_pos (1 / 2 : ℝ)
  nlinarith [Real.exp_one_gt_d9]

theorem detector_exp_six_lower : (4 / 11 : ℝ) ^ 6 < Real.exp (-6) := by
  have hpow : Real.exp 1 ^ 6 < (11 / 4 : ℝ) ^ 6 := by
    gcongr
    exact detector_exp_one_bounds.2
  have hi := one_div_lt_one_div_of_lt (pow_pos (Real.exp_pos 1) 6) hpow
  have hexp : Real.exp (6 : ℝ) = Real.exp 1 ^ 6 := by
    simpa using Real.exp_nat_mul (1 : ℝ) 6
  rw [Real.exp_neg, hexp]
  norm_num only [one_div] at hi
  norm_num at hi ⊢
  exact hi

theorem detector_exp_negative_upper :
    Real.exp (-1) < (3 / 8 : ℝ) ∧ Real.exp (-(1 / 2 : ℝ)) < (48 / 79 : ℝ) := by
  constructor
  · have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 8 / 3)
      detector_exp_one_bounds.1
    rw [Real.exp_neg]
    norm_num [one_div] at h
    exact h
  · have h := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 79 / 48)
      detector_exp_half_lower
    rw [Real.exp_neg]
    norm_num [one_div] at h
    exact h

@[expose] noncomputable def detectorRectangleProbability : ℝ :=
  Real.exp (-6) * (4 - 3 * Real.exp (-1)) * (1 - Real.exp (-(1 / 2 : ℝ)))

theorem detector_rectangle_constant :
    (1 / 384 : ℝ) < detectorRectangleProbability := by
  have ha := detector_exp_six_lower
  have hb : (23 / 8 : ℝ) < 4 - 3 * Real.exp (-1) := by
    linarith [detector_exp_negative_upper.1]
  have hc : (31 / 79 : ℝ) < 1 - Real.exp (-(1 / 2 : ℝ)) := by
    linarith [detector_exp_negative_upper.2]
  have hb0 : 0 < 4 - 3 * Real.exp (-1) := by linarith
  have hc0 : 0 < 1 - Real.exp (-(1 / 2 : ℝ)) := by linarith
  unfold detectorRectangleProbability
  calc
    (1 / 384 : ℝ) < (4 / 11 : ℝ) ^ 6 * (23 / 8) * (31 / 79) := by norm_num
    _ < Real.exp (-6) * (4 - 3 * Real.exp (-1)) *
        (1 - Real.exp (-(1 / 2 : ℝ))) := by
      gcongr

end SchurFormal.Gaussian
