module
public import Schur.RequestGrowthTransfer
public import Mathlib.Data.Nat.Size
public section
namespace SchurFormal.ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem bits_length_le_of_power (x e : ℕ) (hx : x ≤ 2^e) :
    x.bits.length ≤ e+1 := by
  rw [Nat.size_eq_bits_len]
  exact (Nat.size_le_size hx).trans_eq Nat.size_pow

theorem bitLength_linear_of_exponential {f : ℕ → ℕ → ℕ → ℕ}
    (hf : ExponentialBound (fun n kd kp => (f n kd kp : ℝ))) :
    LinearBound (fun n kd kp => (f n kd kp).bits.length) := by
  obtain ⟨C,hC⟩ := hf
  refine ⟨C+1,fun n kd kp hv => ?_⟩
  have h : f n kd kp ≤ 2^(C*inputScale n kd kp) := by
    have hh := (le_abs_self _).trans (hC n kd kp hv)
    dsimp only at hh
    exact_mod_cast hh
  have hs := inputScale_pos n kd kp
  exact (bits_length_le_of_power _ _ h).trans (by rw [add_mul,one_mul]; omega)

theorem bitLength_original_request_bound {f : ℕ → ℕ → ℕ → ℕ}
    (hf : ExponentialBound (fun n kd kp => (f n kd kp : ℝ))) :
    ∃ C : ℝ, 0 < C ∧
      ∀ n kd kp, 0 < n → ∀ delta p : ℝ, 0 < delta → delta < 1/2 → 0 < p → p < 1/2 →
        RequestEncoding delta kd → RequestEncoding p kp →
          ((f n kd kp).bits.length : ℝ) ≤ C*logarithmicScale n delta p := by
  exact linear_to_requested_log (bitLength_linear_of_exponential hf)

end SchurFormal.ControlGrowth
