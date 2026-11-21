module

public import Schur.SamplerPrecisionBudget
public import Mathlib.Tactic

/-! Derived sampler guards from the actual tail and precision inequalities. -/

public section
namespace SchurFormal

theorem samplerSmallBase_tail (J : ℕ) (d : ℝ) (hd : 2 ≤ d) :
    (1 / d) ^ J ≤ (2 : ℝ) ^ (-(J : ℤ)) := by
  have hbase : (1 / d) ≤ (1 / 2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hd
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 / d) hbase J
  have he : (1 / 2 : ℝ) ^ J = (2 : ℝ) ^ (-(J : ℤ)) := by
    rw [zpow_neg, zpow_natCast, div_pow, one_pow, one_div]
  exact hp.trans_eq he

theorem samplerDyadicTail_le32 (J : ℕ) (hJ : 32 ≤ J) :
    (2 : ℝ) ^ (-(J : ℤ)) ≤ 1 / (2 : ℝ) ^ 32 := by
  have h := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (show -(J : ℤ) ≤ -32 by omega)
  norm_num at h ⊢
  exact h

theorem samplerPrecision_pi_trig_guards (u : ℝ) (J : ℕ) (hu : 0 ≤ u) (hJ : 32 ≤ J)
    (hscaled : u * ((J : ℝ) + 1) ^ 2 ≤ 1 / (2 : ℝ) ^ 60) :
    4096 * ((J : ℝ) + 1) ^ 2 * u + 20 * (1 / 25 : ℝ) ^ J ≤ 1 / 8 ∧
      1048576 * ((J : ℝ) + 1) ^ 2 * u + (2 : ℝ) ^ (-(J : ℤ)) ≤ 1 := by
  have htail := samplerDyadicTail_le32 J hJ
  have hatan := samplerSmallBase_tail J 25 (by norm_num)
  norm_num [zpow_neg, zpow_natCast] at hscaled htail hatan ⊢
  constructor <;> nlinarith

theorem samplerPrecision_log_guard (u H ζ a : ℝ) (J : ℕ)
    (hu : 0 ≤ u) (hH : 1 ≤ H) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 4) (ha : 0 < a)
    (hprecision : u ≤ ζ * a / ((2 : ℝ) ^ 60 * H ^ 2 * ((J : ℝ) + 1) ^ 2))
    (htail : (2 : ℝ) ^ (-(J : ℤ)) ≤ ζ * a / ((2 : ℝ) ^ 48 * H)) :
    128 * H * ((J : ℝ) + 1) ^ 2 * u + H * (1 / 9 : ℝ) ^ J ≤ a / 4 := by
  have hH0 : 0 < H := by linarith
  have hmul := (le_div_iff₀ (by positivity :
    0 < (2 : ℝ) ^ 60 * H ^ 2 * ((J : ℝ) + 1) ^ 2)).mp hprecision
  have htailMul := (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ 48 * H)).mp htail
  have hlog := samplerSmallBase_tail J 9 (by norm_num)
  have hlogW := mul_le_mul_of_nonneg_left hlog hH0.le
  have hweight : H * ((J : ℝ) + 1) ^ 2 * u ≤ H ^ 2 * ((J : ℝ) + 1) ^ 2 * u := by
    have h := mul_nonneg (sub_nonneg.mpr hH) (by positivity : 0 ≤ H * ((J : ℝ) + 1) ^ 2 * u)
    nlinarith
  have hζa := mul_le_mul_of_nonneg_right hζ1 ha.le
  norm_num [zpow_neg, zpow_natCast] at hmul htailMul hlogW ⊢
  nlinarith

theorem samplerEntry_budget (E u H ζ a : ℝ) (J : ℕ)
    (hu : 0 ≤ u) (hH : 1 ≤ H) (hζ : 0 < ζ) (ha : 0 < a)
    (hprecision : u ≤ ζ * a / ((2 : ℝ) ^ 60 * H ^ 2 * ((J : ℝ) + 1) ^ 2))
    (htail : (2 : ℝ) ^ (-(J : ℤ)) ≤ ζ * a / ((2 : ℝ) ^ 48 * H))
    (hE : E ≤ (2 : ℝ) ^ 24 * H ^ 2 * ((J : ℝ) + 1) ^ 2 * u / a +
      256 * H * (2 : ℝ) ^ (-(J : ℤ)) / a) :
    E ≤ ζ / 16 := by
  have hH0 : 0 < H := by linarith
  have hround : (2 : ℝ) ^ 24 * H ^ 2 * ((J : ℝ) + 1) ^ 2 * u / a ≤
      ζ / (2 : ℝ) ^ 36 := by
    calc
      _ ≤ (2 : ℝ) ^ 24 * H ^ 2 * ((J : ℝ) + 1) ^ 2 *
          (ζ * a / ((2 : ℝ) ^ 60 * H ^ 2 * ((J : ℝ) + 1) ^ 2)) / a := by gcongr
      _ = _ := by field_simp <;> ring
  have htrunc : 256 * H * (2 : ℝ) ^ (-(J : ℤ)) / a ≤ ζ / (2 : ℝ) ^ 40 := by
    calc
      _ ≤ 256 * H * (ζ * a / ((2 : ℝ) ^ 48 * H)) / a := by gcongr
      _ = _ := by field_simp <;> ring
  norm_num [zpow_neg, zpow_natCast] at hround htrunc hE
  nlinarith

end SchurFormal
