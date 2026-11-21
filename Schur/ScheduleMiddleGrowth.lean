module
public import Schur.ScheduleBaseGrowth
public section
namespace SchurFormal.ControlGrowth
open SchurFormal.ExplicitSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem condition_positive (n kd kp : ℕ) : 0 < (requestParameters n kd kp).t :=
  dyadicRootUp_pos _ _

theorem gap_positive (n kd kp : ℕ) : 0 < (requestParameters n kd kp).r :=
  dyadicRootDown_pos _ _

theorem condition_envelope : Envelope (fun n kd kp => (requestParameters n kd kp).t) := by
  have harg := envelope_div
    (envelope_mul (envelope_const 9) (envelope_pow envelope_dimension 3))
    (envelope_mul (envelope_pow gamma_envelope 2) beta_envelope)
  exact envelope_rootUp harg.1 2 (by norm_num) (by
    intro n kd kp hv
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hv.1
    have hg := gamma_positive n kd kp hv
    have hb := beta_positive n kd kp
    positivity)

theorem gap_envelope : Envelope (fun n kd kp => (requestParameters n kd kp).r) := by
  have harg := envelope_div
    (envelope_mul beta_envelope (envelope_pow gamma_envelope 8))
    (envelope_mul (envelope_mul (envelope_const 576) (envelope_pow condition_envelope 8))
      (envelope_pow envelope_dimension 8))
  exact envelope_rootDown harg 6 (by norm_num) (by
    intro n kd kp hv
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hv.1
    have hg := gamma_positive n kd kp hv
    have hb := beta_positive n kd kp
    have ht := condition_positive n kd kp
    positivity)

theorem K0_envelope : Envelope (fun n kd kp => (requestParameters n kd kp).K0) :=
  envelope_mul (envelope_const 3) condition_envelope

theorem g0_envelope : Envelope (fun n kd kp => (requestParameters n kd kp).g0) :=
  envelope_div gap_envelope (envelope_const 2)

theorem initialError_envelope : Envelope (fun n kd kp => (requestParameters n kd kp).nu) :=
  envelope_min (envelope_div envelope_delta (envelope_const 48))
    (envelope_div gap_envelope
      (envelope_mul (envelope_mul (envelope_const 32) sqrtUpper_envelope) condition_envelope))

theorem gridDepth_linear : LinearBound (fun n kd kp => (requestParameters n kd kp).H) :=
  linear_log2ceil (envelope_div (envelope_const 64) gap_envelope).1 (by
    intro n kd kp hv
    have hg := gap_positive n kd kp
    positivity)

theorem subdivisionDepth_linear :
    LinearBound (fun n kd kp => (requestParameters n kd kp).D) :=
  linear_mul_const gridDepth_linear 2

theorem envelope_dyadic_of_linear {f : ℕ → ℕ → ℕ → ℕ} (hf : LinearBound f) :
    Envelope (fun n kd kp => dyadicValue (f n kd kp)) := by
  constructor
  · refine ⟨0,fun n kd kp hv => ?_⟩
    rw [zero_mul,pow_zero,abs_of_pos (by unfold dyadicValue; positivity)]
    exact dyadicValue_le_one _
  · obtain ⟨C,hC⟩ := hf
    refine ⟨C,fun n kd kp hv => ?_⟩
    rw [abs_of_pos (by unfold dyadicValue; positivity)]
    simp only [dyadicValue,zpow_neg,zpow_natCast,inv_inv]
    exact pow_le_pow_right₀ (by norm_num) (hC n kd kp hv)

theorem gridStep_envelope :
    Envelope (fun n kd kp => (requestParameters n kd kp).gridStep) :=
  envelope_mul (envelope_const 8) (envelope_dyadic_of_linear gridDepth_linear)

theorem blockCondition_envelope :
    Envelope (fun n kd kp => (requestParameters n kd kp).K) :=
  envelope_mul (envelope_mul (envelope_const 3) envelope_dimension) K0_envelope

theorem gridMargin_envelope :
    Envelope (fun n kd kp => (requestParameters n kd kp).eta) :=
  envelope_div (envelope_mul gridStep_envelope beta_envelope)
    (envelope_mul (envelope_const 8) envelope_dimension)

theorem gridWord_linear :
    LinearBound (fun n kd kp => (requestParameters n kd kp).mG) :=
  linear_log2ceil
    (envelope_div (envelope_mul (envelope_const 8) envelope_dimension) beta_envelope).1 (by
      intro n kd kp hv
      have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hv.1
      have hb := beta_positive n kd kp
      positivity)

theorem globalError_envelope :
    Envelope (fun n kd kp => (requestParameters n kd kp).mu) :=
  envelope_min (envelope_div envelope_delta (envelope_const 12))
    (envelope_min
      (envelope_div g0_envelope
        (envelope_mul (envelope_mul (envelope_const 32) sqrtUpper_envelope) K0_envelope))
      (envelope_div gridMargin_envelope (envelope_mul (envelope_const 4) K0_envelope)))

theorem localError_envelope :
    Envelope (fun n kd kp => (requestParameters n kd kp).d) :=
  envelope_min
    (envelope_div globalError_envelope (envelope_of_linear subdivisionDepth_linear))
    (envelope_div gridMargin_envelope
      (envelope_mul (envelope_mul (envelope_const 16) envelope_dimension) blockCondition_envelope))

theorem rangeThreshold_envelope :
    Envelope (fun n kd kp => (requestParameters n kd kp).s) :=
  envelope_rootDown
    (envelope_div beta_envelope (envelope_pow envelope_dimension 3)) 2 (by norm_num) (by
      intro n kd kp hv
      have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hv.1
      have hb := beta_positive n kd kp
      positivity)

theorem rangeError_envelope :
    Envelope (fun n kd kp => (requestParameters n kd kp).epsilon) :=
  envelope_div (envelope_mul rangeThreshold_envelope localError_envelope) (envelope_const 64)

theorem projectorError_envelope :
    Envelope (fun n kd kp => (requestParameters n kd kp).tau) :=
  envelope_min (envelope_div (envelope_const 1) (envelope_mul (envelope_const 16) envelope_dimension))
    (envelope_div rangeError_envelope (envelope_mul (envelope_const 4) gaussianCutoff_envelope))

theorem entryError_envelope :
    Envelope (fun n kd kp => (requestParameters n kd kp).zeta) :=
  envelope_min (envelope_const (1/4))
    (envelope_min
      (envelope_div rangeError_envelope
        (envelope_mul (envelope_mul (envelope_const 16) blockCondition_envelope) envelope_dimension))
      (envelope_div initialError_envelope
        (envelope_mul (envelope_mul (envelope_const 8) gamma_envelope) sqrtUpper_envelope)))

end SchurFormal.ControlGrowth
