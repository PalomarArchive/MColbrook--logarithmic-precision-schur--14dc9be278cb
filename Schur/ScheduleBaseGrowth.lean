module
public import Schur.ControlDyadic
public section
namespace SchurFormal.ControlGrowth
open SchurFormal.ExplicitSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem dyadicValue_lt_half (k : ℕ) (hk : 2 ≤ k) : dyadicValue k < 1/2 := by
  have h : dyadicValue k ≤ (2 : ℝ) ^ (-(2 : ℤ)) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  norm_num at h ⊢
  linarith

theorem valid_parameters_domain (n kd kp : ℕ) (hv : Valid n kd kp) :
    PrecisionSchedule.Domain (requestParameters n kd kp).toData :=
  parameters_domain n hv.1 _ _ _
    (by unfold dyadicValue; positivity) (dyadicValue_lt_half kd hv.2.1)
    (by unfold dyadicValue; positivity) (dyadicValue_lt_half kp hv.2.2)
    (sqrtUpper64_positive n hv.1)

theorem beta_envelope : Envelope (fun n kd kp => (requestParameters n kd kp).beta) := by
  change Envelope (fun _ _ kp => dyadicValue kp / 8)
  exact envelope_div envelope_failure (envelope_const 8)

theorem beta_positive (n kd kp : ℕ) : 0 < (requestParameters n kd kp).beta := by
  change 0 < dyadicValue kp / 8
  unfold dyadicValue
  positivity

theorem confidenceEll_linear :
    LinearBound (fun n kd kp => (requestParameters n kd kp).ell) := by
  have harg := envelope_div
    (envelope_mul (envelope_const 8) (envelope_pow envelope_dimension 3))
    beta_envelope
  have hlin := linear_log2ceil harg.1 (by
    intro n kd kp hv
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hv.1
    have hb := beta_positive n kd kp
    positivity)
  change LinearBound (fun n kd kp => max 19
    (Nat.ceil (Real.log (8*(n : ℝ)^3/(requestParameters n kd kp).beta)/Real.log 2)))
  exact linear_max (linear_const 19) hlin

theorem cutoffWidth_linear :
    LinearBound (fun n _ kp => cutoffWidth n (dyadicValue kp)) := by
  obtain ⟨C,hC⟩ := confidenceEll_linear
  refine ⟨C,fun n kd kp hv => ?_⟩
  exact (cutoffWidth_le_ell n (dyadicValue kp)).trans (hC n kd kp hv)

theorem cutoffWidth_envelope : Envelope (fun n kd kp => (requestParameters n kd kp).W) :=
  envelope_of_linear cutoffWidth_linear

theorem gaussianCutoff_envelope :
    Envelope (fun n kd kp => (requestParameters n kd kp).VG) := by
  exact envelope_mul envelope_dimension cutoffWidth_envelope

theorem exponential_domination {f g : ℕ → ℕ → ℕ → ℝ}
    (hf : ExponentialBound f)
    (hg : ∀ n kd kp, Valid n kd kp → |g n kd kp| ≤ |f n kd kp|) :
    ExponentialBound g := by
  obtain ⟨C,hC⟩ := hf
  exact ⟨C,fun n kd kp hv => (hg n kd kp hv).trans (hC n kd kp hv)⟩

theorem sqrtUpper_envelope :
    Envelope (fun n kd kp => (requestParameters n kd kp).sigma) := by
  constructor
  · apply exponential_domination (exponential_mul (exponential_const 2) exponential_dimension)
    intro n kd kp hv
    change |sqrtUpper64 n| ≤ |2 * (n : ℝ)|
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hv.1
    have hroot : Real.sqrt (n : ℝ) ≤ n := by
      apply Real.sqrt_le_iff.mpr
      exact ⟨by positivity,by nlinarith⟩
    rw [abs_of_pos (sqrtUpper64_positive n hv.1),abs_of_pos (by positivity)]
    exact (sqrtUpper64_upper n hv.1).trans (by linarith)
  · refine ⟨0,fun n kd kp hv => ?_⟩
    change |(sqrtUpper64 n)⁻¹| ≤ (2 : ℝ)^(0*inputScale n kd kp)
    rw [zero_mul,pow_zero,abs_of_pos (inv_pos.mpr (sqrtUpper64_positive n hv.1))]
    apply (inv_le_one₀ (sqrtUpper64_positive n hv.1)).mpr
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hv.1
    have hroot : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      simpa using Real.sqrt_le_sqrt hn1
    exact hroot.trans (sqrtUpper64_lower n)

theorem gamma_positive (n kd kp : ℕ) (hv : Valid n kd kp) :
    0 < (requestParameters n kd kp).gamma := by
  exact (amplitude_domain n hv.1 (dyadicValue kd) (dyadicValue kp)
    (by unfold dyadicValue; positivity) (dyadicValue_lt_half kd hv.2.1)).1

theorem gamma_envelope :
    Envelope (fun n kd kp => (requestParameters n kd kp).gamma) := by
  have hroot := envelope_rootUp
    (envelope_mul (envelope_const 16) gaussianCutoff_envelope).1 1 (by norm_num) (by
      intro n kd kp hv
      have hvg := (valid_parameters_domain n kd kp hv).gaussian_positive
      positivity)
  have h := envelope_div envelope_delta hroot
  simpa only [requestParameters,parameters,confidenceAmplitude,dyadicRootUp,
    Real.logb,div_one,div_eq_mul_inv,zpow_neg,zpow_natCast,Nat.cast_one,inv_one,mul_one] using h

end SchurFormal.ControlGrowth
