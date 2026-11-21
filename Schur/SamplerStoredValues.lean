module

public import Schur.SamplerRoundedPi
public import Schur.ExactRepresentation

/-! Stored sampler values and exact binary shifts used by the actual code. -/

public section
namespace SchurFormal
set_option autoImplicit false

theorem samplerOddStates_stored (b : ℕ) (hb : 2 ≤ b) (w ratio : ℝ)
    (negative : ℕ → Bool) (J : ℕ) :
    qrRoundReal b (samplerOddStates b w ratio negative J).2 =
      (samplerOddStates b w ratio negative J).2 := by
  cases J with
  | zero => simp [samplerOddStates, qrRoundReal, roundBits, realValue, floatZero]
  | succ J =>
    exact roundBits_value_idempotent b hb _

theorem samplerAtanReciprocal_stored (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (d : ℝ) :
    qrRoundReal b (samplerAtanReciprocal b J d) = samplerAtanReciprocal b J d :=
  samplerOddStates_stored b hb _ _ _ J

theorem qrRoundReal_scaled_stored (b : ℕ) (hb : 2 ≤ b) (x : ℝ)
    (hx : qrRoundReal b x = x) (e : ℤ) :
    qrRoundReal b (x * (2 : ℝ)^e) = x * (2 : ℝ)^e := by
  have h := roundBits_exact_scaled b hb (roundBits b x) (roundBits_correct b hb x).1 e
  change qrRoundReal b (qrRoundReal b x * (2 : ℝ)^e) =
    qrRoundReal b x * (2 : ℝ)^e at h
  simpa only [hx] using h

theorem samplerRoundedPi_stored (b : ℕ) (hb : 2 ≤ b) (J : ℕ) :
    qrRoundReal b (samplerRoundedPi b J) = samplerRoundedPi b J :=
  roundBits_value_idempotent b hb _

end SchurFormal
