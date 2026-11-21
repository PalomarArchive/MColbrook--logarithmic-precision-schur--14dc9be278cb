module

public import Schur.SamplerOddRoundoff
public import Schur.SamplerLogInput
public import Mathlib.Tactic

/-! A concrete finite rounded reduced logarithm, with the cached scalar
power and sum recurrence. Its quadratic-J bound is sufficient for the
sampler's final prescribed error allowance. -/

public section

namespace SchurFormal

@[expose] noncomputable def samplerReducedLog (b J : ℕ) (v : ℝ) : ℝ :=
  let w := samplerLogArgument b v
  2 * (samplerOddStates b w (qrRoundReal b (w ^ 2)) (fun _ => false) J).2

theorem samplerOddExactSum_log (J : ℕ) (v : ℝ) :
    2 * samplerOddExactSum ((v - 1) / (v + 1)) (fun _ => false) J = samplerLogSeries J v := by
  simp only [samplerOddExactSum, samplerSigned, Bool.false_eq_true, ite_false, samplerLogSeries]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  norm_cast

theorem samplerReducedLog_roundoff (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (v : ℝ)
    (hv : 1 ≤ v) (hv2 : v ≤ 2) (hu : roundingUnit b ≤ 1 / 64)
    (hsmall : (J : ℝ) * roundingUnit b ≤ 1 / 64) :
    |samplerReducedLog b J v - samplerLogSeries J v| ≤
      64 * (J : ℝ) ^ 2 * roundingUnit b := by
  let t := (v - 1) / (v + 1)
  let w := samplerLogArgument b v
  obtain ⟨_, hw, hew⟩ := samplerLogArgument_bounds b hb v hv hv2 hu
  obtain ⟨ht0, ht3⟩ := samplerLog_reduced_argument v hv hv2
  have ht : |t| ≤ 1 / 3 := by simpa only [t, abs_of_nonneg ht0] using ht3
  obtain ⟨hr, her⟩ := samplerOddRatio_bounds b hb w t hu hw ht hew
  have h := samplerOddStates_sum_error b hb w (qrRoundReal b (w ^ 2)) t
    (fun _ => false) J hu hsmall hw hr ht hew her
  rw [← samplerOddExactSum_log J v]
  change |2 * (samplerOddStates b w (qrRoundReal b (w ^ 2)) (fun _ => false) J).2 -
      2 * samplerOddExactSum t (fun _ => false) J| ≤ _
  rw [← mul_sub, abs_mul]
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

theorem samplerReducedLog_error (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (v : ℝ)
    (hv : 1 ≤ v) (hv2 : v ≤ 2) (hu : roundingUnit b ≤ 1 / 64)
    (hsmall : (J : ℝ) * roundingUnit b ≤ 1 / 64) :
    |samplerReducedLog b J v - Real.log v| ≤
      64 * (J : ℝ) ^ 2 * roundingUnit b + (1 / 9 : ℝ) ^ J := by
  have hR := samplerReducedLog_roundoff b hb J v hv hv2 hu hsmall
  have hT := samplerLogSeries_error J v hv hv2
  exact (abs_sub_le (samplerReducedLog b J v) (samplerLogSeries J v) (Real.log v)).trans
    (add_le_add hR hT)

end SchurFormal
