module
public import Schur.ControlEnvelope
public section
namespace SchurFormal.ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem logb_le_nat_of_le_power {x : ℝ} (hx : 0 < x) (e : ℕ)
    (h : x ≤ (2 : ℝ) ^ e) : Real.logb 2 x ≤ e := by
  apply (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hx).mpr
  simpa only [Real.rpow_natCast] using h

theorem dyadicRootUp_le_power {x : ℝ} (hx : 0 < x) (k e : ℕ) (hk : 0 < k)
    (h : x ≤ (2 : ℝ) ^ e) :
    dyadicRootUp x k ≤ (2 : ℝ) ^ e := by
  unfold dyadicRootUp
  apply pow_le_pow_right₀ (by norm_num)
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ (Nat.cast_pos.mpr hk)).mpr
  have he := logb_le_nat_of_le_power hx e h
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  nlinarith

theorem dyadicRootDown_le_power {x : ℝ} (hx : 0 < x) (k e : ℕ) (hk : 0 < k)
    (h : x ≤ (2 : ℝ) ^ e) :
    dyadicRootDown x k ≤ (2 : ℝ) ^ e := by
  have he := logb_le_nat_of_le_power hx e h
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hdiv : Real.logb 2 x / (k : ℝ) ≤ e :=
    (div_le_iff₀ (Nat.cast_pos.mpr hk)).mpr (by nlinarith)
  have hfloor : Int.floor (Real.logb 2 x / (k : ℝ)) ≤ (e : ℤ) := by
    exact_mod_cast (Int.floor_le (Real.logb 2 x / (k : ℝ))).trans hdiv
  calc
    _ ≤ (2 : ℝ) ^ (e : ℤ) := zpow_le_zpow_right₀ (by norm_num) hfloor
    _ = _ := by rw [zpow_natCast]

theorem dyadicRootDown_inverse_le_power {x : ℝ} (hx : 0 < x) (k e : ℕ)
    (hk : 0 < k) (h : x⁻¹ ≤ (2 : ℝ) ^ e) :
    (dyadicRootDown x k)⁻¹ ≤ (2 : ℝ) ^ e := by
  have he := logb_le_nat_of_le_power (inv_pos.mpr hx) e h
  have hlog : -(e : ℝ) ≤ Real.logb 2 x := by
    unfold Real.logb at *
    rw [Real.log_inv, neg_div] at he
    linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have hdiv : -(e : ℝ) ≤ Real.logb 2 x / (k : ℝ) :=
    (le_div_iff₀ (Nat.cast_pos.mpr hk)).mpr (by nlinarith)
  have hfloor : -(e : ℤ) ≤ Int.floor (Real.logb 2 x / (k : ℝ)) := by
    apply Int.le_floor.mpr
    simpa only [Int.cast_neg, Int.cast_natCast] using hdiv
  unfold dyadicRootDown
  rw [← zpow_neg]
  calc
    _ ≤ (2 : ℝ) ^ (e : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ = _ := by rw [zpow_natCast]

theorem exponential_rootUp {f : ℕ → ℕ → ℕ → ℝ}
    (hf : ExponentialBound f) (k : ℕ) (hk : 0 < k)
    (hpos : ∀ n kd kp, Valid n kd kp → 0 < f n kd kp) :
    ExponentialBound (fun n kd kp => dyadicRootUp (f n kd kp) k) := by
  obtain ⟨C,hC⟩ := hf
  refine ⟨C,fun n kd kp hv => ?_⟩
  rw [abs_of_pos (dyadicRootUp_pos _ _)]
  exact dyadicRootUp_le_power (hpos n kd kp hv) k _ hk
    ((le_abs_self _).trans (hC n kd kp hv))

theorem envelope_rootUp {f : ℕ → ℕ → ℕ → ℝ}
    (hf : ExponentialBound f) (k : ℕ) (hk : 0 < k)
    (hpos : ∀ n kd kp, Valid n kd kp → 0 < f n kd kp) :
    Envelope (fun n kd kp => dyadicRootUp (f n kd kp) k) := by
  refine ⟨exponential_rootUp hf k hk hpos,0,fun n kd kp hv => ?_⟩
  rw [zero_mul,pow_zero,abs_of_pos (inv_pos.mpr (dyadicRootUp_pos _ _))]
  exact (inv_le_one₀ (dyadicRootUp_pos _ _)).mpr (dyadicRootUp_ge_one _ _)

theorem envelope_rootDown {f : ℕ → ℕ → ℕ → ℝ}
    (hf : Envelope f) (k : ℕ) (hk : 0 < k)
    (hpos : ∀ n kd kp, Valid n kd kp → 0 < f n kd kp) :
    Envelope (fun n kd kp => dyadicRootDown (f n kd kp) k) := by
  constructor
  · obtain ⟨C,hC⟩ := hf.1
    refine ⟨C,fun n kd kp hv => ?_⟩
    rw [abs_of_pos (dyadicRootDown_pos _ _)]
    exact dyadicRootDown_le_power (hpos n kd kp hv) k _ hk
      ((le_abs_self _).trans (hC n kd kp hv))
  · obtain ⟨C,hC⟩ := hf.2
    refine ⟨C,fun n kd kp hv => ?_⟩
    rw [abs_of_pos (inv_pos.mpr (dyadicRootDown_pos _ _))]
    exact dyadicRootDown_inverse_le_power (hpos n kd kp hv) k _ hk
      ((le_abs_self _).trans (hC n kd kp hv))

theorem dyadicValue_le_one (k : ℕ) : dyadicValue k ≤ 1 := by
  unfold dyadicValue
  calc
    _ ≤ (2 : ℝ) ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ = 1 := by norm_num

theorem envelope_delta : Envelope (fun _ kd _ => dyadicValue kd) := by
  constructor
  · refine ⟨0,fun n kd kp hv => ?_⟩
    rw [zero_mul,pow_zero,abs_of_pos (by unfold dyadicValue; positivity)]
    exact dyadicValue_le_one kd
  · refine ⟨1,fun n kd kp hv => ?_⟩
    rw [one_mul,abs_of_pos (by unfold dyadicValue; positivity)]
    simp only [dyadicValue,zpow_neg,zpow_natCast,inv_inv]
    exact pow_le_pow_right₀ (by norm_num) (exponent_le_inputScale n kd kp).1

theorem envelope_failure : Envelope (fun _ _ kp => dyadicValue kp) := by
  constructor
  · refine ⟨0,fun n kd kp hv => ?_⟩
    rw [zero_mul,pow_zero,abs_of_pos (by unfold dyadicValue; positivity)]
    exact dyadicValue_le_one kp
  · refine ⟨1,fun n kd kp hv => ?_⟩
    rw [one_mul,abs_of_pos (by unfold dyadicValue; positivity)]
    simp only [dyadicValue,zpow_neg,zpow_natCast,inv_inv]
    exact pow_le_pow_right₀ (by norm_num) (exponent_le_inputScale n kd kp).2

theorem envelope_dimension : Envelope (fun n _ _ => (n : ℝ)) := by
  refine ⟨exponential_dimension,0,fun n kd kp hv => ?_⟩
  simpa only [zero_mul,pow_zero] using natural_inverse_le_one n

end SchurFormal.ControlGrowth
