module
public import Schur.RequestSchedule
public section
namespace SchurFormal.ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def inputScale (n kd kp : ℕ) : ℕ :=
  Nat.ceil (Real.log (n : ℝ) / Real.log 2) + kd + kp + 1

theorem inputScale_pos (n kd kp : ℕ) : 0 < inputScale n kd kp := by
  unfold inputScale
  omega

theorem dimension_le_power (n kd kp : ℕ) (hn : 0 < n) :
    (n : ℝ) ≤ (2 : ℝ) ^ inputScale n kd kp := by
  exact (log2Ceil_power_bound _ (Nat.cast_pos.mpr hn)).trans
    (pow_le_pow_right₀ (by norm_num) (by unfold inputScale; omega))

theorem exponent_le_inputScale (n kd kp : ℕ) :
    kd ≤ inputScale n kd kp ∧ kp ≤ inputScale n kd kp := by
  unfold inputScale
  omega

theorem positive_nat_le_two_power (k : ℕ) :
    (k : ℝ) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, pow_succ]
    have hp : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith

theorem real_log2ceil_le {x : ℝ} (hx : 0 < x) (e : ℕ)
    (hxup : x ≤ (2 : ℝ) ^ e) :
    Nat.ceil (Real.log x / Real.log 2) ≤ e := by
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  calc
    Real.log x ≤ Real.log ((2 : ℝ) ^ e) := Real.log_le_log hx hxup
    _ = (e : ℝ) * Real.log 2 := Real.log_pow 2 e

@[expose] def Valid (n kd kp : ℕ) : Prop := 0 < n ∧ 2 ≤ kd ∧ 2 ≤ kp

@[expose] def ExponentialBound (f : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∃ C : ℕ, ∀ n kd kp, Valid n kd kp →
    |f n kd kp| ≤ (2 : ℝ) ^ (C * inputScale n kd kp)

@[expose] def LinearBound (f : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∃ C : ℕ, ∀ n kd kp, Valid n kd kp →
    f n kd kp ≤ C * inputScale n kd kp

theorem exponential_const (c : ℝ) :
    ExponentialBound (fun _ _ _ => c) := by
  let C := Nat.ceil (Real.log (|c|+1) / Real.log 2)
  refine ⟨C, fun n kd kp hv => ?_⟩
  have hc : |c|+1 ≤ (2 : ℝ) ^ C :=
    log2Ceil_power_bound _ (by positivity)
  exact (by linarith : |c| ≤ |c|+1).trans (hc.trans
    (pow_le_pow_right₀ (by norm_num)
      (Nat.le_mul_of_pos_right C (inputScale_pos n kd kp))))

theorem exponential_dimension : ExponentialBound (fun n _ _ => (n : ℝ)) := by
  refine ⟨1, fun n kd kp hv => ?_⟩
  simpa only [one_mul, abs_of_nonneg (show (0 : ℝ) ≤ n from Nat.cast_nonneg n)] using
    dimension_le_power n kd kp hv.1

theorem exponential_mul {f g : ℕ → ℕ → ℕ → ℝ}
    (hf : ExponentialBound f) (hg : ExponentialBound g) :
    ExponentialBound (fun n kd kp => f n kd kp * g n kd kp) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨C+D,fun n kd kp hv => ?_⟩
  rw [abs_mul]
  calc
    _ ≤ (2 : ℝ) ^ (C*inputScale n kd kp) * (2 : ℝ) ^ (D*inputScale n kd kp) :=
      mul_le_mul (hC n kd kp hv) (hD n kd kp hv)
        (abs_nonneg _) (by positivity)
    _ = _ := by rw [← pow_add, add_mul]

theorem exponential_add {f g : ℕ → ℕ → ℕ → ℝ}
    (hf : ExponentialBound f) (hg : ExponentialBound g) :
    ExponentialBound (fun n kd kp => f n kd kp + g n kd kp) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨max C D + 1,fun n kd kp hv => ?_⟩
  have hcf : |f n kd kp| ≤ (2 : ℝ) ^ (max C D * inputScale n kd kp) :=
    (hC n kd kp hv).trans (pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_right _ (le_max_left C D)))
  have hcg : |g n kd kp| ≤ (2 : ℝ) ^ (max C D * inputScale n kd kp) :=
    (hD n kd kp hv).trans (pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_right _ (le_max_right C D)))
  calc
    _ ≤ |f n kd kp| + |g n kd kp| := abs_add_le _ _
    _ ≤ (2 : ℝ) ^ (max C D * inputScale n kd kp) * 2 := by linarith
    _ = (2 : ℝ) ^ (max C D * inputScale n kd kp + 1) := by rw [pow_succ]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by
      rw [add_mul, one_mul]
      have := inputScale_pos n kd kp
      omega)

theorem exponential_pow {f : ℕ → ℕ → ℕ → ℝ}
    (hf : ExponentialBound f) (k : ℕ) :
    ExponentialBound (fun n kd kp => f n kd kp ^ k) := by
  obtain ⟨C,hC⟩ := hf
  refine ⟨C*k,fun n kd kp hv => ?_⟩
  rw [abs_pow]
  calc
    _ ≤ ((2 : ℝ) ^ (C*inputScale n kd kp)) ^ k :=
      pow_le_pow_left₀ (abs_nonneg _) (hC n kd kp hv) k
    _ = _ := by rw [← pow_mul]; congr 1; ring

theorem linear_log2ceil {f : ℕ → ℕ → ℕ → ℝ}
    (hf : ExponentialBound f)
    (hpos : ∀ n kd kp, Valid n kd kp → 0 < f n kd kp) :
    LinearBound (fun n kd kp => Nat.ceil (Real.log (f n kd kp) / Real.log 2)) := by
  obtain ⟨C,hC⟩ := hf
  refine ⟨C,fun n kd kp hv => ?_⟩
  exact real_log2ceil_le (hpos n kd kp hv) _
    ((le_abs_self _).trans (hC n kd kp hv))

theorem exponential_of_linear {f : ℕ → ℕ → ℕ → ℕ}
    (hf : LinearBound f) :
    ExponentialBound (fun n kd kp => (f n kd kp : ℝ)) := by
  obtain ⟨C,hC⟩ := hf
  refine ⟨C,fun n kd kp hv => ?_⟩
  rw [abs_of_nonneg (Nat.cast_nonneg _)]
  exact (positive_nat_le_two_power _).trans
    (pow_le_pow_right₀ (by norm_num) (hC n kd kp hv))

theorem requestEncoding_valid (n kd kp : ℕ) (hn : 0 < n)
    (delta p : ℝ) (hd : delta < 1/2) (hp : p < 1/2)
    (hkd : RequestEncoding delta kd) (hkp : RequestEncoding p kp) :
    Valid n kd kp := by
  refine ⟨hn,?_,?_⟩
  · by_contra h
    have hk : kd = 0 ∨ kd = 1 := by omega
    rcases hk with rfl | rfl <;> norm_num [RequestEncoding,dyadicValue] at hkd <;> linarith
  · by_contra h
    have hk : kp = 0 ∨ kp = 1 := by omega
    rcases hk with rfl | rfl <;> norm_num [RequestEncoding,dyadicValue] at hkp <;> linarith

end SchurFormal.ControlGrowth
