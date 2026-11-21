module

public import Schur.ScalarCount
public import Mathlib.Data.Nat.Size

public section

namespace SchurFormal.NaturalWordBounds

set_option autoImplicit false

theorem bits_length_le_of_lt_pow2 (m B : ℕ) (h : m < 2 ^ B) : m.bits.length ≤ B := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr h

theorem lt_pow2_bits_length (m : ℕ) : m < 2 ^ m.bits.length := by
  simpa only [Nat.size_eq_bits_len] using Nat.lt_size_self m

theorem bits_length_le_self (m : ℕ) : m.bits.length ≤ m :=
  bits_length_le_of_lt_pow2 m m Nat.lt_two_pow_self

theorem bits_length_le_of_real_pow2 (m B : ℕ) (h : (m : ℝ) < (2 : ℝ) ^ B) :
    m.bits.length ≤ B := by
  apply bits_length_le_of_lt_pow2
  exact_mod_cast h

theorem bits_length_add_le (a b : ℕ) :
    (a + b).bits.length ≤ max a.bits.length b.bits.length + 1 := by
  let B := max a.bits.length b.bits.length
  have ha : a < 2 ^ B := (lt_pow2_bits_length a).trans_le
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) (le_max_left _ _))
  have hb : b < 2 ^ B := (lt_pow2_bits_length b).trans_le
    (pow_le_pow_right₀ (by norm_num : 1 ≤ (2 : ℕ)) (le_max_right _ _))
  apply bits_length_le_of_lt_pow2
  change a + b < 2 ^ (B + 1)
  rw [pow_succ]
  omega

theorem bits_length_mul_le (a b : ℕ) :
    (a * b).bits.length ≤ a.bits.length + b.bits.length := by
  apply bits_length_le_of_lt_pow2
  calc
    a * b ≤ a * 2 ^ b.bits.length := Nat.mul_le_mul_left a (lt_pow2_bits_length b).le
    _ < 2 ^ a.bits.length * 2 ^ b.bits.length :=
      Nat.mul_lt_mul_of_pos_right (lt_pow2_bits_length a) (by positivity)
    _ = _ := by rw [pow_add]

theorem bits_length_pow2_le (e : ℕ) : (2 ^ e).bits.length ≤ e + 1 := by
  apply bits_length_le_of_lt_pow2
  rw [pow_succ]
  have hpos : 0 < (2 : ℕ) ^ e := by positivity
  omega

theorem bits_length_le_log2_ceil_add_one (m : ℕ) (hm : 0 < m) :
    m.bits.length ≤ Nat.ceil (Real.log (m : ℝ) / Real.log 2) + 1 := by
  let B := Nat.ceil (Real.log (m : ℝ) / Real.log 2)
  have hmR : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpow : (m : ℝ) ≤ (2 : ℝ) ^ B := log2Ceil_power_bound _ hmR
  have hstep : (2 : ℝ) ^ B < (2 : ℝ) ^ (B + 1) := by
    rw [pow_succ]
    have hp : 0 < (2 : ℝ) ^ B := by positivity
    linarith
  exact bits_length_le_of_real_pow2 m (B + 1) (hpow.trans_lt hstep)

end SchurFormal.NaturalWordBounds
