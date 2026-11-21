module

public import Schur.SamplerScheduleGuards
public import Mathlib.Tactic

/-! The combined arithmetic ledger retains the manuscript's final constants. -/

public section
namespace SchurFormal

theorem samplerEntry_ledger (u H a : ℝ) (J : ℕ) (hu : 0 ≤ u) (hH : 1 ≤ H)
    (ha : 0 < a) (ha1 : a ≤ 1) :
    9 * H * u +
      3 * (128 * H * ((J : ℝ) + 1) ^ 2 * u + H * (1 / 9 : ℝ) ^ J) / a +
      2 * H * (1048576 * ((J : ℝ) + 1) ^ 2 * u + (2 : ℝ) ^ (-(J : ℤ))) +
      2 * H * (7 * u + 2 * (4096 * ((J : ℝ) + 1) ^ 2 * u + 20 * (1 / 25 : ℝ) ^ J)) ≤
      (2 : ℝ) ^ 24 * H ^ 2 * ((J : ℝ) + 1) ^ 2 * u / a +
        256 * H * (2 : ℝ) ^ (-(J : ℤ)) / a := by
  let S := ((J : ℝ) + 1) ^ 2
  let t := (2 : ℝ) ^ (-(J : ℤ))
  let D := H * u
  let C := H * S * u
  let B := H * S * u / a
  let F := H ^ 2 * S * u / a
  let W := H * t
  let V := H * t / a
  have hH0 : 0 < H := by linarith
  have hS : 1 ≤ S := by dsimp [S]; nlinarith [show (0 : ℝ) ≤ (J : ℝ) by positivity]
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hDC : D ≤ C := by
    have h := mul_le_mul_of_nonneg_left hS (by positivity : 0 ≤ H * u)
    dsimp [D, C] at *
    nlinarith
  have hCB : C ≤ B := by
    apply (le_div_iff₀ ha).mpr
    have h := mul_le_mul_of_nonneg_left ha1 (by positivity : 0 ≤ H * S * u)
    dsimp [C] at *
    nlinarith
  have hBF : B ≤ F := by
    dsimp [B, F]
    apply div_le_div_of_nonneg_right _ ha.le
    have hH2 : H ≤ H ^ 2 := by nlinarith
    have h := mul_le_mul_of_nonneg_right hH2 (by positivity : 0 ≤ S * u)
    nlinarith
  have hWV : W ≤ V := by
    apply (le_div_iff₀ ha).mpr
    have h := mul_le_mul_of_nonneg_left ha1 (by positivity : 0 ≤ H * t)
    dsimp [W] at *
    nlinarith
  have hlog : (1 / 9 : ℝ) ^ J ≤ t := samplerSmallBase_tail J 9 (by norm_num)
  have hatan : (1 / 25 : ℝ) ^ J ≤ t := samplerSmallBase_tail J 25 (by norm_num)
  calc
    _ ≤ 9 * H * u + 3 * (128 * H * S * u + H * t) / a +
        2 * H * (1048576 * S * u + t) +
        2 * H * (7 * u + 2 * (4096 * S * u + 20 * t)) := by
      dsimp [S, t] at *
      gcongr
    _ = 23 * D + 384 * B + 2113536 * C + 82 * W + 3 * V := by
      dsimp [D, B, C, W, V]
      ring
    _ ≤ 2113943 * F + 85 * V := by nlinarith
    _ ≤ (2 : ℝ) ^ 24 * F + 256 * V := by norm_num; nlinarith
    _ = _ := by dsimp [F, V, S, t]; ring

end SchurFormal
