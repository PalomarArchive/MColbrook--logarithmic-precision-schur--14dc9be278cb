module
public import Schur.RequestLogScale
public import Schur.ControlEnvelope
public section
namespace SchurFormal.ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem linear_to_requested_log {f : ℕ → ℕ → ℕ → ℕ} (hf : LinearBound f) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n kd kp, 0 < n →
      ∀ delta p : ℝ, 0 < delta → delta < 1/2 → 0 < p → p < 1/2 →
      RequestEncoding delta kd → RequestEncoding p kp →
      (f n kd kp : ℝ) ≤ C * logarithmicScale n delta p := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨((a : ℝ)+1)*(3/Real.log 2),by positivity,?_⟩
  intro n kd kp hn delta p hd hdhalf hp hphalf hkd hkp
  have hv := requestEncoding_valid n kd kp hn delta p hdhalf hphalf hkd hkp
  have hf0 : (f n kd kp : ℝ) ≤ (a : ℝ)*(inputScale n kd kp : ℝ) := by
    exact_mod_cast ha n kd kp hv
  have hscale := inputScale_le_requested_log n kd kp hn delta p hd hdhalf hp hphalf hkd hkp
  have hL : 0 < logarithmicScale n delta p :=
    lt_trans (by positivity) (logarithmicScale_lower n hn delta p hd hdhalf hp hphalf)
  calc
    _ ≤ (a : ℝ)*(inputScale n kd kp : ℝ) := hf0
    _ ≤ (a : ℝ)*((3/Real.log 2)*logarithmicScale n delta p) :=
      mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg a)
    _ ≤ _ := by
      have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 3) hl2]

theorem exponential_to_requested_log {f : ℕ → ℕ → ℕ → ℝ} (hf : ExponentialBound f) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n kd kp, 0 < n →
      ∀ delta p : ℝ, 0 < delta → delta < 1/2 → 0 < p → p < 1/2 →
      RequestEncoding delta kd → RequestEncoding p kp →
      |f n kd kp| ≤ Real.exp (C * logarithmicScale n delta p) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨3*((a : ℝ)+1),by positivity,?_⟩
  intro n kd kp hn delta p hd hdhalf hp hphalf hkd hkp
  have hv := requestEncoding_valid n kd kp hn delta p hdhalf hphalf hkd hkp
  have hscale := inputScale_le_requested_log n kd kp hn delta p hd hdhalf hp hphalf hkd hkp
  have hL : 0 < logarithmicScale n delta p :=
    lt_trans (by positivity) (logarithmicScale_lower n hn delta p hd hdhalf hp hphalf)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  calc
    _ ≤ (2 : ℝ)^(a*inputScale n kd kp) := ha n kd kp hv
    _ = Real.exp (((a : ℝ)*(inputScale n kd kp : ℝ))*Real.log 2) := by
      simpa only [Nat.cast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
        (Real.exp_nat_mul (Real.log 2) (a*inputScale n kd kp)).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hs : (inputScale n kd kp : ℝ)*Real.log 2 ≤ 3*logarithmicScale n delta p := by
        have hh := (le_div_iff₀ hl2).mp (show (inputScale n kd kp : ℝ) ≤
          (3*logarithmicScale n delta p)/Real.log 2 by
            simpa only [div_mul_eq_mul_div] using hscale)
        exact hh
      nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg a)]

end SchurFormal.ControlGrowth
