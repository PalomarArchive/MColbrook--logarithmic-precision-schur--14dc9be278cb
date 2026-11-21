module

public import Schur.ConfidenceSchedule
public import Schur.IntegerSelectors

public section
namespace SchurFormal.ExplicitSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def cutoffWidth (n : ℕ) (p : ℝ) : ℕ :=
  Nat.ceil (Real.sqrt (confidenceEll n (p / 8) : ℝ))

@[expose] noncomputable def gaussianCutoff (n : ℕ) (p : ℝ) : ℝ :=
  (n : ℝ) * (cutoffWidth n p : ℝ)

theorem cutoffWidth_positive (n : ℕ) (p : ℝ) : 0 < cutoffWidth n p := by
  have hell : 19 ≤ confidenceEll n (p / 8) := le_max_left _ _
  have hellR : 0 < (confidenceEll n (p / 8) : ℝ) := by exact_mod_cast (show 0 < confidenceEll n (p / 8) by omega)
  exact Nat.ceil_pos.mpr (Real.sqrt_pos.mpr hellR)

theorem cutoffWidth_le_ell (n : ℕ) (p : ℝ) :
    cutoffWidth n p ≤ confidenceEll n (p / 8) := by
  rw [cutoffWidth, ← SelectorVM.ceilingSqrt_eq_realCeil]
  apply (SelectorVM.ceilingSqrt_le_iff _ _).mpr
  have hell : 1 ≤ confidenceEll n (p / 8) := by
    have h : 19 ≤ confidenceEll n (p / 8) := le_max_left _ _
    omega
  simpa using Nat.mul_le_mul_left (confidenceEll n (p / 8)) hell

theorem gaussianCutoff_ge_one (n : ℕ) (hn : 0 < n) (p : ℝ) :
    (1 : ℝ) ≤ gaussianCutoff n p := by
  have hw : 1 ≤ cutoffWidth n p := cutoffWidth_positive n p
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hwR : (1 : ℝ) ≤ cutoffWidth n p := by exact_mod_cast hw
  simpa only [gaussianCutoff, one_mul] using
    mul_le_mul hnR hwR (by norm_num : (0 : ℝ) ≤ 1) (Nat.cast_nonneg n)

theorem amplitude_domain (n : ℕ) (hn : 0 < n) (delta p : ℝ)
    (hdelta : 0 < delta) (hdelta1 : delta < 1 / 2) :
    0 < confidenceAmplitude delta (gaussianCutoff n p) ∧
      confidenceAmplitude delta (gaussianCutoff n p) ≤ 1 := by
  have hVG := gaussianCutoff_ge_one n hn p
  have hVG0 : 0 < gaussianCutoff n p := by linarith
  obtain ⟨hg, hbudget⟩ := confidenceAmplitude_budget delta _ hdelta hVG0
  have hmono := mul_le_mul_of_nonneg_left hVG hg.le
  simp only [mul_one] at hmono
  exact ⟨hg, by linarith⟩

@[expose] noncomputable def gridDepth (r : ℝ) : ℕ :=
  Nat.ceil (Real.log (64 / r) / Real.log 2)

theorem gridDepth_positive (r : ℝ) (hr : 0 < r) (hr1 : r ≤ 1) :
    0 < gridDepth r := by
  have hratio : 1 < 64 / r := by
    apply (lt_div_iff₀ hr).mpr
    linarith
  exact Nat.ceil_pos.mpr (div_pos (Real.log_pos hratio) (Real.log_pos (by norm_num)))

theorem gridDepth_power (r : ℝ) (hr : 0 < r) :
    (64 : ℝ) ≤ (2 : ℝ) ^ gridDepth r * r := by
  have h := log2Ceil_power_bound (64 / r) (by positivity : 0 < 64 / r)
  exact (div_le_iff₀ hr).mp h

theorem gridStep_budget (r : ℝ) (hr : 0 < r) :
    8 * (2 : ℝ) ^ (-(gridDepth r : ℤ)) ≤ (r / 2) / 4 := by
  have hpow := gridDepth_power r hr
  rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  apply (div_le_iff₀ (pow_pos (by norm_num : (0 : ℝ) < 2) _)).mpr
  nlinarith

end SchurFormal.ExplicitSchedule
