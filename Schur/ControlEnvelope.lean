module
public import Schur.ControlGrowth
public section
namespace SchurFormal.ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def Envelope (f : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ExponentialBound f ∧ ExponentialBound (fun n kd kp => (f n kd kp)⁻¹)

theorem envelope_const (c : ℝ) : Envelope (fun _ _ _ => c) :=
  ⟨exponential_const c, exponential_const c⁻¹⟩

theorem envelope_inv {f : ℕ → ℕ → ℕ → ℝ} (hf : Envelope f) :
    Envelope (fun n kd kp => (f n kd kp)⁻¹) := by
  exact ⟨hf.2,by simpa only [inv_inv] using hf.1⟩

theorem envelope_mul {f g : ℕ → ℕ → ℕ → ℝ}
    (hf : Envelope f) (hg : Envelope g) :
    Envelope (fun n kd kp => f n kd kp * g n kd kp) := by
  refine ⟨exponential_mul hf.1 hg.1,?_⟩
  simpa only [mul_inv] using exponential_mul hf.2 hg.2

theorem envelope_div {f g : ℕ → ℕ → ℕ → ℝ}
    (hf : Envelope f) (hg : Envelope g) :
    Envelope (fun n kd kp => f n kd kp / g n kd kp) := by
  simpa only [div_eq_mul_inv] using envelope_mul hf (envelope_inv hg)

theorem envelope_pow {f : ℕ → ℕ → ℕ → ℝ} (hf : Envelope f) (k : ℕ) :
    Envelope (fun n kd kp => f n kd kp ^ k) := by
  refine ⟨exponential_pow hf.1 k,?_⟩
  simpa only [inv_pow] using exponential_pow hf.2 k

theorem exponential_choice {f g h : ℕ → ℕ → ℕ → ℝ}
    (hf : ExponentialBound f) (hg : ExponentialBound g)
    (hh : ∀ n kd kp, Valid n kd kp →
      h n kd kp = f n kd kp ∨ h n kd kp = g n kd kp) :
    ExponentialBound h := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨max C D,fun n kd kp hv => ?_⟩
  rcases hh n kd kp hv with he | he
  · rw [he]
    exact (hC n kd kp hv).trans (pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_right _ (le_max_left C D)))
  · rw [he]
    exact (hD n kd kp hv).trans (pow_le_pow_right₀ (by norm_num)
      (Nat.mul_le_mul_right _ (le_max_right C D)))

theorem envelope_min {f g : ℕ → ℕ → ℕ → ℝ}
    (hf : Envelope f) (hg : Envelope g) :
    Envelope (fun n kd kp => min (f n kd kp) (g n kd kp)) := by
  constructor
  · apply exponential_choice hf.1 hg.1
    intro n kd kp hv
    rcases le_total (f n kd kp) (g n kd kp) with h | h
    · exact Or.inl (min_eq_left h)
    · exact Or.inr (min_eq_right h)
  · apply exponential_choice hf.2 hg.2
    intro n kd kp hv
    rcases le_total (f n kd kp) (g n kd kp) with h | h
    · exact Or.inl (congrArg Inv.inv (min_eq_left h))
    · exact Or.inr (congrArg Inv.inv (min_eq_right h))

theorem envelope_max {f g : ℕ → ℕ → ℕ → ℝ}
    (hf : Envelope f) (hg : Envelope g) :
    Envelope (fun n kd kp => max (f n kd kp) (g n kd kp)) := by
  constructor
  · apply exponential_choice hf.1 hg.1
    intro n kd kp hv
    rcases le_total (f n kd kp) (g n kd kp) with h | h
    · exact Or.inr (max_eq_right h)
    · exact Or.inl (max_eq_left h)
  · apply exponential_choice hf.2 hg.2
    intro n kd kp hv
    rcases le_total (f n kd kp) (g n kd kp) with h | h
    · exact Or.inr (congrArg Inv.inv (max_eq_right h))
    · exact Or.inl (congrArg Inv.inv (max_eq_left h))

theorem natural_inverse_le_one (k : ℕ) : |(k : ℝ)⁻¹| ≤ 1 := by
  by_cases hk : k = 0
  · simp [hk]
  · have hk0 : 0 < k := Nat.pos_of_ne_zero hk
    rw [abs_of_nonneg (by positivity)]
    apply (inv_le_one₀ (Nat.cast_pos.mpr hk0)).mpr
    exact_mod_cast hk0

theorem envelope_of_linear {f : ℕ → ℕ → ℕ → ℕ} (hf : LinearBound f) :
    Envelope (fun n kd kp => (f n kd kp : ℝ)) := by
  refine ⟨exponential_of_linear hf,0,fun n kd kp hv => ?_⟩
  simpa only [zero_mul,pow_zero] using natural_inverse_le_one (f n kd kp)

theorem linear_const (k : ℕ) : LinearBound (fun _ _ _ => k) := by
  exact ⟨k,fun n kd kp hv => Nat.le_mul_of_pos_right k (inputScale_pos n kd kp)⟩

theorem linear_add {f g : ℕ → ℕ → ℕ → ℕ} (hf : LinearBound f) (hg : LinearBound g) :
    LinearBound (fun n kd kp => f n kd kp + g n kd kp) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨C+D,fun n kd kp hv => ?_⟩
  rw [add_mul]
  exact Nat.add_le_add (hC n kd kp hv) (hD n kd kp hv)

theorem linear_mul_const {f : ℕ → ℕ → ℕ → ℕ} (hf : LinearBound f) (k : ℕ) :
    LinearBound (fun n kd kp => k*f n kd kp) := by
  obtain ⟨C,hC⟩ := hf
  refine ⟨k*C,fun n kd kp hv => ?_⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left k (hC n kd kp hv)

theorem linear_max {f g : ℕ → ℕ → ℕ → ℕ} (hf : LinearBound f) (hg : LinearBound g) :
    LinearBound (fun n kd kp => max (f n kd kp) (g n kd kp)) := by
  obtain ⟨C,hC⟩ := hf
  obtain ⟨D,hD⟩ := hg
  refine ⟨max C D,fun n kd kp hv => max_le
    ((hC n kd kp hv).trans (Nat.mul_le_mul_right _ (le_max_left C D)))
    ((hD n kd kp hv).trans (Nat.mul_le_mul_right _ (le_max_right C D)))⟩

theorem envelope_add_positive {f g : ℕ → ℕ → ℕ → ℝ}
    (hf : Envelope f) (hg : ExponentialBound g)
    (hfpos : ∀ n kd kp, Valid n kd kp → 0 < f n kd kp)
    (hgpos : ∀ n kd kp, Valid n kd kp → 0 ≤ g n kd kp) :
    Envelope (fun n kd kp => f n kd kp + g n kd kp) := by
  refine ⟨exponential_add hf.1 hg,?_⟩
  obtain ⟨C,hC⟩ := hf.2
  refine ⟨C,fun n kd kp hv => ?_⟩
  have hf0 := hfpos n kd kp hv
  have hg0 := hgpos n kd kp hv
  have hs0 : 0 < f n kd kp + g n kd kp := by positivity
  rw [abs_of_pos (inv_pos.mpr hs0)]
  exact ((inv_le_inv₀ hs0 hf0).mpr (by linarith)).trans
    ((le_abs_self _).trans (hC n kd kp hv))

end SchurFormal.ControlGrowth
