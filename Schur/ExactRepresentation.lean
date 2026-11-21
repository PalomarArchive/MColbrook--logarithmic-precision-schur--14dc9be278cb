module

public import Schur.Rounding
public import Schur.ScalarCount

/-! Exactness of the binary primitive on values already representable at
the selected precision. These lemmas concern values, rather than the
non-unique significand/scale representation. -/

public section

namespace SchurFormal

theorem roundBits_exact_grid (b : ℕ) (_hb : 2 ≤ b) (x : ℝ) (hx : x ≠ 0)
    (m : ℤ)
    (hm : x / (2 : ℝ) ^
      (Int.floor (Real.log |x| / Real.log 2) - (b : ℤ) + 1) = (m : ℝ)) :
    realValue (roundBits b x) = x := by
  let e := Int.floor (Real.log |x| / Real.log 2) - (b : ℤ) + 1
  have hfloor : Int.floor (x / (2 : ℝ) ^ e + 1 / 2) = m := by
    rw [show x / (2 : ℝ) ^ e = (m : ℝ) from hm]
    have hhalf : Int.floor ((m : ℝ) + 1 / 2) = m := by
      apply Int.floor_eq_iff.mpr
      constructor <;> norm_num
    exact hhalf
  have hbinade := binaryBinade x hx
  have hscale : 0 < (2 : ℝ) ^ e := by positivity
  have hpow : (2 : ℝ) ^
      (Int.floor (Real.log |x| / Real.log 2) + 1) = (2 : ℝ) ^ b * (2 : ℝ) ^ e := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    dsimp [e]
    omega
  have hscaled : |(m : ℝ)| < (2 : ℝ) ^ b := by
    rw [← hm, abs_div, abs_of_pos hscale]
    exact (div_lt_iff₀ hscale).mpr (by simpa only [hpow] using hbinade.2)
  have hcarry : ¬(2 : ℤ) ^ b ≤ (m.natAbs : ℤ) := by
    have habs : |m| < (2 : ℤ) ^ b := by exact_mod_cast hscaled
    simpa only [Int.natCast_natAbs, not_le] using habs
  rw [roundBits, ite_eq_right hx]
  change realValue (if (2 : ℤ) ^ b ≤
    (Int.floor (x / (2 : ℝ) ^ e + 1 / 2)).natAbs then
      ⟨Int.floor (x / (2 : ℝ) ^ e + 1 / 2) / 2, e + 1⟩ else
      ⟨Int.floor (x / (2 : ℝ) ^ e + 1 / 2), e⟩) = x
  rw [hfloor, ite_eq_right hcarry]
  change (m : ℝ) * (2 : ℝ) ^ e = x
  exact (div_eq_iff (ne_of_gt hscale)).mp hm |>.symm

theorem representable_rounding_scale_le (b : ℕ) (x : BinaryFloat)
    (hx : fitsPrecision b x) (hvalue : realValue x ≠ 0) :
    Int.floor (Real.log |realValue x| / Real.log 2) - (b : ℤ) + 1 ≤ x.scale := by
  let k := Int.floor (Real.log |realValue x| / Real.log 2)
  have hbinade : (2 : ℝ) ^ k ≤ |realValue x| := (binaryBinade _ hvalue).1
  have hsig : |(x.significand : ℝ)| < (2 : ℝ) ^ b := by
    have hcast : |x.significand| < (2 : ℤ) ^ b := by
      simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using
        (show (x.significand.natAbs : ℤ) < ((2 ^ b : ℕ) : ℤ) by exact_mod_cast hx)
    exact_mod_cast hcast
  have hupper : |realValue x| < (2 : ℝ) ^ ((b : ℤ) + x.scale) := by
    rw [realValue, abs_mul,
      abs_of_pos (show 0 < (2 : ℝ) ^ x.scale by positivity)]
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    exact mul_lt_mul_of_pos_right hsig (zpow_pos (by norm_num) _)
  have hk : k < (b : ℤ) + x.scale := by
    by_contra hn
    have he : (b : ℤ) + x.scale ≤ k := le_of_not_gt hn
    have hz := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) he
    linarith
  change k - (b : ℤ) + 1 ≤ x.scale
  omega

theorem roundBits_exact_representable (b : ℕ) (hb : 2 ≤ b) (x : BinaryFloat)
    (hx : fitsPrecision b x) : realValue (roundBits b (realValue x)) = realValue x := by
  by_cases hzero : realValue x = 0
  · rw [hzero]
    simp [roundBits, realValue, floatZero]
  let e := Int.floor (Real.log |realValue x| / Real.log 2) - (b : ℤ) + 1
  have he : e ≤ x.scale := representable_rounding_scale_le b x hx hzero
  let d := (x.scale - e).toNat
  have hd : (d : ℤ) = x.scale - e := Int.toNat_of_nonneg (sub_nonneg.mpr he)
  have hm : realValue x / (2 : ℝ) ^ e =
      ((x.significand * (2 : ℤ) ^ d : ℤ) : ℝ) := by
    rw [realValue, mul_div_assoc, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [← hd, zpow_natCast]
    push_cast
    rfl
  exact roundBits_exact_grid b hb _ hzero _ hm

theorem roundBits_exact_dyadic (b : ℕ) (hb : 2 ≤ b) (m e : ℤ)
    (hm : m.natAbs < 2 ^ b) :
    realValue (roundBits b ((m : ℝ) * (2 : ℝ) ^ e)) = (m : ℝ) * (2 : ℝ) ^ e :=
  roundBits_exact_representable b hb ⟨m, e⟩ hm

theorem roundBits_exact_powerTwo (b : ℕ) (hb : 2 ≤ b) (e : ℤ) :
    realValue (roundBits b ((2 : ℝ) ^ e)) = (2 : ℝ) ^ e := by
  have hpow : (1 : ℕ) < 2 ^ b := by
    exact one_lt_pow₀ (by norm_num) (by omega)
  simpa using roundBits_exact_dyadic b hb 1 e hpow

theorem roundBits_exact_integer (b : ℕ) (hb : 2 ≤ b) (m : ℤ)
    (hm : m.natAbs < 2 ^ b) : realValue (roundBits b (m : ℝ)) = (m : ℝ) := by
  simpa using roundBits_exact_dyadic b hb m 0 hm

theorem roundBits_exact_uniform (b m : ℕ) (hb : 2 ≤ b) (hmb : m ≤ b)
    (j : Fin (2 ^ m)) :
    realValue (roundBits b ((j.val : ℝ) / (2 : ℝ) ^ m)) =
      (j.val : ℝ) / (2 : ℝ) ^ m := by
  have hj : (j.val : ℤ).natAbs < 2 ^ b := by
    simpa only [Int.natAbs_natCast] using j.isLt.trans_le
      (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hmb)
  simpa only [Int.cast_natCast, zpow_neg, zpow_natCast, div_eq_mul_inv] using
    roundBits_exact_dyadic b hb (j.val : ℤ) (-(m : ℤ)) hj

theorem gridCoefficient_bound (H m : ℕ) (j : Fin (2 ^ m)) (k : ℤ)
    (hk : |k| ≤ (2 : ℤ) ^ H) :
    (j.val + k * (2 : ℤ) ^ m).natAbs < 2 ^ (H + m + 1) := by
  have hj : (j.val : ℤ) < (2 : ℤ) ^ m := by exact_mod_cast j.isLt
  have hj0 : 0 ≤ (j.val : ℤ) := by positivity
  have hp : 0 ≤ (2 : ℤ) ^ m := by positivity
  have hpH : (1 : ℤ) ≤ 2 ^ H := one_le_pow₀ (by norm_num)
  have hsum := abs_add_le (j.val : ℤ) (k * (2 : ℤ) ^ m)
  rw [abs_of_nonneg hj0, abs_mul, abs_of_nonneg hp] at hsum
  have hkprod := mul_le_mul_of_nonneg_right hk hp
  have hstrict : |(j.val : ℤ) + k * (2 : ℤ) ^ m| <
      ((2 : ℤ) ^ H + 1) * (2 : ℤ) ^ m := by nlinarith
  have hupper : ((2 : ℤ) ^ H + 1) * (2 : ℤ) ^ m ≤ (2 : ℤ) ^ (H + m + 1) := by
    rw [pow_succ, pow_add]
    nlinarith
  have hcast : ((j.val + k * (2 : ℤ) ^ m).natAbs : ℤ) <
      ((2 ^ (H + m + 1) : ℕ) : ℤ) := by
    simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using
      hstrict.trans_le hupper
  exact_mod_cast hcast

theorem gridCoordinate_dyadic (H m : ℕ) (j : Fin (2 ^ m)) (k : ℤ) :
    8 * (2 : ℝ) ^ (-(H : ℤ)) * ((j.val : ℝ) / (2 : ℝ) ^ m + (k : ℝ)) =
      ((j.val + k * (2 : ℤ) ^ m : ℤ) : ℝ) *
        (2 : ℝ) ^ (3 - (H : ℤ) - (m : ℤ)) := by
  have he : (3 : ℤ) - H - m = 3 + (-(H : ℤ)) + (-(m : ℤ)) := by omega
  rw [he, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  push_cast
  norm_num only [zpow_ofNat, zpow_neg, zpow_natCast]
  field_simp

theorem roundBits_exact_gridCoordinate (b H m : ℕ) (hb : 2 ≤ b)
    (hsize : H + m + 4 ≤ b) (j : Fin (2 ^ m)) (k : ℤ)
    (hk : |k| ≤ (2 : ℤ) ^ H) :
    realValue (roundBits b
      (8 * (2 : ℝ) ^ (-(H : ℤ)) * ((j.val : ℝ) / (2 : ℝ) ^ m + (k : ℝ)))) =
      8 * (2 : ℝ) ^ (-(H : ℤ)) * ((j.val : ℝ) / (2 : ℝ) ^ m + (k : ℝ)) := by
  rw [gridCoordinate_dyadic]
  exact roundBits_exact_dyadic b hb _ _ ((gridCoefficient_bound H m j k hk).trans_le
    (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (by omega)))

theorem roundBits_exact_scaled (b : ℕ) (hb : 2 ≤ b) (x : BinaryFloat)
    (hx : fitsPrecision b x) (e : ℤ) :
    realValue (roundBits b (realValue x * (2 : ℝ) ^ e)) =
      realValue x * (2 : ℝ) ^ e := by
  have hvalue : realValue x * (2 : ℝ) ^ e =
      realValue (⟨x.significand, x.scale + e⟩ : BinaryFloat) := by
    simp only [realValue, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_assoc]
  rw [hvalue]
  exact roundBits_exact_representable b hb _ hx

theorem roundBits_exact_half (b : ℕ) (hb : 2 ≤ b) (x : BinaryFloat)
    (hx : fitsPrecision b x) :
    realValue (roundBits b (realValue x / 2)) = realValue x / 2 := by
  simpa only [zpow_neg_one, div_eq_mul_inv] using roundBits_exact_scaled b hb x hx (-1)

theorem roundBits_value_idempotent (b : ℕ) (hb : 2 ≤ b) (x : ℝ) :
    realValue (roundBits b (realValue (roundBits b x))) = realValue (roundBits b x) :=
  roundBits_exact_representable b hb _ (roundBits_correct b hb x).1

theorem roundBits_wider_exact (b c : ℕ) (hc : 2 ≤ c) (hbc : b ≤ c)
    (x : BinaryFloat) (hx : fitsPrecision b x) :
    realValue (roundBits c (realValue x)) = realValue x := by
  apply roundBits_exact_representable c hc x
  exact hx.trans_le (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hbc)

theorem roundBits_exact_seriesCoefficient (b J a c : ℕ) (hb : 2 ≤ b)
    (hprecision : 2 * Nat.ceil (Real.log (2 * (J : ℝ) + 2) / Real.log 2) + 2 ≤ b)
    (ha : a ≤ 2 * J + 2) (hc : c ≤ 2 * J + 2) :
    realValue (roundBits b ((a * c : ℕ) : ℝ)) = ((a * c : ℕ) : ℝ) := by
  let k := Nat.ceil (Real.log (2 * (J : ℝ) + 2) / Real.log 2)
  have hM : 2 * J + 2 ≤ 2 ^ k := by
    have h : ((2 * J + 2 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
      push_cast
      exact log2Ceil_power_bound (2 * (J : ℝ) + 2) (by positivity)
    exact_mod_cast h
  have hac : a * c ≤ 2 ^ (2 * k) := by
    calc
      a * c ≤ (2 ^ k) * (2 ^ k) := Nat.mul_le_mul (ha.trans hM) (hc.trans hM)
      _ = 2 ^ (2 * k) := by rw [two_mul, pow_add]
  have hkb : 2 * k < b := by change 2 * k + 2 ≤ b at hprecision; omega
  have hfit : (a * c : ℕ) < 2 ^ b := hac.trans_lt
    (pow_lt_pow_right₀ (by norm_num : (1 : ℕ) < 2) hkb)
  simpa only [Int.cast_natCast, Int.natAbs_natCast] using
    roundBits_exact_integer b hb ((a * c : ℕ) : ℤ) hfit

end SchurFormal
