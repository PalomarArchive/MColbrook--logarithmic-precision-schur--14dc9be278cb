module
public import Schur.ScheduleLateGrowth
public section
namespace SchurFormal.ControlGrowth
open SchurFormal.ExplicitSchedule SchurFormal.PrecisionSchedule
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

theorem exponential_finite_choice {I : Type*} [Fintype I]
    (f : I → ℕ → ℕ → ℕ → ℝ) (g : ℕ → ℕ → ℕ → ℝ)
    (hf : ∀ i, ExponentialBound (f i))
    (hg : ∀ n kd kp, Valid n kd kp → ∃ i, g n kd kp = f i n kd kp) :
    ExponentialBound g := by
  classical
  choose C hC using hf
  refine ⟨∑ i, C i,fun n kd kp hv => ?_⟩
  obtain ⟨i,hi⟩ := hg n kd kp hv
  rw [hi]
  exact (hC i n kd kp hv).trans (pow_le_pow_right₀ (by norm_num)
    (Nat.mul_le_mul_right _ (Finset.single_le_sum (fun j hj => Nat.zero_le _) (Finset.mem_univ i))))

theorem envelope_finite_choice {I : Type*} [Fintype I]
    (f : I → ℕ → ℕ → ℕ → ℝ) (g : ℕ → ℕ → ℕ → ℝ)
    (hf : ∀ i, Envelope (f i))
    (hg : ∀ n kd kp, Valid n kd kp → ∃ i, g n kd kp = f i n kd kp) :
    Envelope g := by
  refine ⟨exponential_finite_choice f g (fun i => (hf i).1) hg,
    exponential_finite_choice
      (fun i n kd kp => (f i n kd kp)⁻¹)
      (fun n kd kp => (g n kd kp)⁻¹) (fun i => (hf i).2) ?_⟩
  intro n kd kp hv
  obtain ⟨i,hi⟩ := hg n kd kp hv
  exact ⟨i,congrArg Inv.inv hi⟩

theorem formationDenominator_envelope :
    Envelope (fun n kd kp => 1+(requestParameters n kd kp).gamma*
      (requestParameters n kd kp).W) :=
  envelope_add_positive (envelope_const 1)
    (envelope_mul gamma_envelope cutoffWidth_envelope).1
    (by intros; norm_num) (by
      intro n kd kp hv
      have h := valid_parameters_domain n kd kp hv
      exact mul_nonneg h.gamma_nonnegative h.cutoff_nonnegative)

theorem conditionPlusOne_envelope :
    Envelope (fun n kd kp => (requestParameters n kd kp).K+1) :=
  envelope_add_positive blockCondition_envelope (exponential_const 1)
    (by intro n kd kp hv; exact (valid_parameters_domain n kd kp hv).condition_positive)
    (by intros; norm_num)

theorem accuracyRow_envelope (i : Fin 10) :
    Envelope (fun n kd kp => accuracyRow (requestParameters n kd kp).toData i) := by
  fin_cases i
  · exact envelope_const (1/4)
  · exact envelope_div initialError_envelope
      (envelope_mul (envelope_mul (envelope_const 64) sqrtUpper_envelope)
        formationDenominator_envelope)
  · exact envelope_div rangeError_envelope
      (envelope_mul (envelope_mul (envelope_const 32) blockCondition_envelope)
        gaussianCutoff_envelope)
  · exact envelope_div localError_envelope
      (envelope_mul (envelope_const 128) sqrtUpper_envelope)
  · exact envelope_div envelope_delta
      (envelope_mul (envelope_const 1024) (envelope_of_linear subdivisionDepth_linear))
  · exact envelope_div (envelope_const 1)
      (envelope_mul (envelope_mul (envelope_const 64) envelope_dimension)
        blockCondition_envelope)
  · exact envelope_div projectorError_envelope
      (envelope_mul (envelope_const 4) conditionPlusOne_envelope)
  · exact envelope_div (envelope_const 1)
      (envelope_mul (envelope_const 16)
        (envelope_pow (envelope_mul blockCondition_envelope signBound_envelope) 2))
  · exact envelope_div (envelope_const 1)
      (envelope_mul
        (envelope_mul (envelope_mul (envelope_const ((2 : ℝ)^31))
          (envelope_nat_add_one NewtonCount_linear)) (envelope_pow blockCondition_envelope 8))
        (envelope_pow signBound_envelope 16))
  · exact envelope_div projectorError_envelope
      (envelope_mul
        (envelope_mul (envelope_mul (envelope_const ((2 : ℝ)^16))
          (envelope_nat_add_one NewtonCount_linear)) (envelope_pow blockCondition_envelope 5))
        (envelope_pow signBound_envelope 9))

theorem minimumAccuracy_envelope :
    Envelope (fun n kd kp => minimumAccuracy (requestParameters n kd kp).toData) := by
  apply envelope_finite_choice
    (fun i n kd kp => accuracyRow (requestParameters n kd kp).toData i)
    _ accuracyRow_envelope
  intro n kd kp hv
  classical
  have hm := Finset.min'_mem (accuracySet (requestParameters n kd kp).toData)
    (accuracySet_nonempty _)
  obtain ⟨i,hi,heq⟩ := Finset.mem_image.mp hm
  exact ⟨i,heq.symm⟩


end SchurFormal.ControlGrowth
