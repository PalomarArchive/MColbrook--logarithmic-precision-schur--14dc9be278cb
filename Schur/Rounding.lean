module

public import Schur.Model
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Correctness of the exact binary rounding primitive specified in Model. -/

public section

namespace SchurFormal

theorem binaryBinade (x : ℝ) (hx : x ≠ 0) :
    let k := Int.floor (Real.log |x| / Real.log 2)
    (2 : ℝ) ^ k ≤ |x| ∧ |x| < (2 : ℝ) ^ (k + 1) := by
  let k := Int.floor (Real.logb 2 |x|)
  have hpos : 0 < |x| := abs_pos.mpr hx
  have hlo := (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hpos).mp
    (Int.floor_le (Real.logb 2 |x|))
  have hfloor : Real.logb 2 |x| < ((k + 1 : ℤ) : ℝ) := by
    simpa only [Int.cast_add, Int.cast_one] using
      (Int.lt_floor_add_one (Real.logb 2 |x|))
  have hhi := (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2) hpos).mp hfloor
  constructor
  · simpa only [Real.rpow_intCast, k, Real.logb] using hlo
  · simpa only [Real.rpow_intCast, k, Real.logb] using hhi

theorem nearestInteger_error (y : ℝ) :
    |((Int.floor (y + 1 / 2) : ℤ) : ℝ) - y| ≤ 1 / 2 := by
  have hlo := Int.floor_le (y + 1 / 2)
  have hhi := Int.lt_floor_add_one (y + 1 / 2)
  apply abs_le.mpr
  constructor <;> linarith

theorem nearestInteger_natAbs_le (b : ℕ) (y : ℝ)
    (hy : |y| < (2 : ℝ) ^ b) :
    (Int.floor (y + 1 / 2)).natAbs ≤ 2 ^ b := by
  let m := Int.floor (y + 1 / 2)
  have hlow := (abs_lt.mp hy).1
  have hupp := (abs_lt.mp hy).2
  have hmlo := Int.floor_le (y + 1 / 2)
  have hmhi := Int.lt_floor_add_one (y + 1 / 2)
  have hrealLow : -((2 : ℝ) ^ b) - 1 < (m : ℝ) := by dsimp [m]; linarith
  have hrealUpp : (m : ℝ) < (2 : ℝ) ^ b + 1 := by dsimp [m]; linarith
  have hintLow : -(((2 ^ b : ℕ) : ℤ)) - 1 < m := by exact_mod_cast hrealLow
  have hintUpp : m < ((2 ^ b : ℕ) : ℤ) + 1 := by exact_mod_cast hrealUpp
  have habs : |m| ≤ ((2 ^ b : ℕ) : ℤ) := by
    apply abs_le.mpr
    constructor <;> omega
  have hnatCast : (m.natAbs : ℤ) ≤ ((2 ^ b : ℕ) : ℤ) := by
    simpa only [Int.natCast_natAbs] using habs
  exact_mod_cast hnatCast

theorem carry_fitsPrecision (b : ℕ) (hb : 2 ≤ b) (m : ℤ)
    (hm : m.natAbs ≤ 2 ^ b) : fitsPrecision b ⟨m / 2, 0⟩ := by
  have hp : (4 : ℤ) ≤ (2 : ℤ) ^ b := by
    calc
      4 = (2 : ℤ) ^ 2 := by norm_num
      _ ≤ (2 : ℤ) ^ b := pow_le_pow_right₀ (by norm_num) hb
  have hmabs : |m| ≤ (2 : ℤ) ^ b := by
    have hcast := (show (m.natAbs : ℤ) ≤ ((2 ^ b : ℕ) : ℤ) by exact_mod_cast hm)
    simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hout : |m / 2| < (2 : ℤ) ^ b := by
    rcases abs_le.mp hmabs with ⟨hlo, hhi⟩
    apply abs_lt.mpr
    constructor <;> omega
  change (m / 2).natAbs < 2 ^ b
  have hcast : ((m / 2).natAbs : ℤ) < ((2 ^ b : ℕ) : ℤ) := by
    simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using hout
  exact_mod_cast hcast

theorem carry_preservesValue (b : ℕ) (hb : 2 ≤ b) (m e : ℤ)
    (hm : m.natAbs = 2 ^ b) :
    realValue ⟨m / 2, e + 1⟩ = (m : ℝ) * (2 : ℝ) ^ e := by
  have habs : |m| = (2 : ℤ) ^ b := by
    have hcast := congrArg (fun n : ℕ => (n : ℤ)) hm
    simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using hcast
  have hpow : (2 : ℤ) ^ b = 2 * (2 : ℤ) ^ (b - 1) := by
    have hb' : b = b - 1 + 1 := by omega
    conv_lhs => rw [hb', pow_succ]
    ring
  have hmdiv : (m / 2) * 2 = m := by
    by_cases hm0 : 0 ≤ m
    · rw [abs_of_nonneg hm0, hpow] at habs
      omega
    · rw [abs_of_neg (lt_of_not_ge hm0), hpow] at habs
      omega
  have hmcast : ((m / 2 : ℤ) : ℝ) * 2 = (m : ℝ) := by exact_mod_cast hmdiv
  change ((m / 2 : ℤ) : ℝ) * (2 : ℝ) ^ (e + 1) = _
  rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  calc
    ((m / 2 : ℤ) : ℝ) * ((2 : ℝ) ^ e * 2) =
        (((m / 2 : ℤ) : ℝ) * 2) * (2 : ℝ) ^ e := by ring
    _ = _ := by rw [hmcast]

theorem roundBits_correct (b : ℕ) (hb : 2 ≤ b) (x : ℝ) :
    fitsPrecision b (roundBits b x) ∧
      |realValue (roundBits b x) - x| ≤ (2 : ℝ) ^ (-(b : ℤ)) * |x| := by
  by_cases hx : x = 0
  · subst x
    constructor
    · simp [roundBits, fitsPrecision, floatZero]
    · simp [roundBits, realValue, floatZero]
  let k := Int.floor (Real.log |x| / Real.log 2)
  let e := k - (b : ℤ) + 1
  let m := Int.floor (x / (2 : ℝ) ^ e + 1 / 2)
  have hbinade : (2 : ℝ) ^ k ≤ |x| ∧ |x| < (2 : ℝ) ^ (k + 1) :=
    binaryBinade x hx
  have hscale : 0 < (2 : ℝ) ^ e := by positivity
  have hscaleNe : (2 : ℝ) ^ e ≠ 0 := ne_of_gt hscale
  have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ b * (2 : ℝ) ^ e := by
    have hexp : k + 1 = (b : ℤ) + e := by dsimp [e]; omega
    rw [hexp, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  have hscaled : |x / (2 : ℝ) ^ e| < (2 : ℝ) ^ b := by
    rw [abs_div, abs_of_pos hscale]
    apply (div_lt_iff₀ hscale).2
    simpa only [hpow] using hbinade.2
  have hmBound : m.natAbs ≤ 2 ^ b := nearestInteger_natAbs_le b _ hscaled
  have hround : roundBits b x =
      if (2 : ℤ) ^ b ≤ (m.natAbs : ℤ) then ⟨m / 2, e + 1⟩ else ⟨m, e⟩ := by
    simp only [roundBits, if_neg hx]
    rfl
  have hvalue : realValue (roundBits b x) = (m : ℝ) * (2 : ℝ) ^ e := by
    rw [hround]
    split_ifs with hc
    · have hmEq : m.natAbs = 2 ^ b := by
        have hcnat : 2 ^ b ≤ m.natAbs := by exact_mod_cast hc
        omega
      exact carry_preservesValue b hb m e hmEq
    · rfl
  have hnearest := nearestInteger_error (x / (2 : ℝ) ^ e)
  have herror : |(m : ℝ) * (2 : ℝ) ^ e - x| ≤ (1 / 2) * (2 : ℝ) ^ e := by
    have hid : (m : ℝ) * (2 : ℝ) ^ e - x =
        ((m : ℝ) - x / (2 : ℝ) ^ e) * (2 : ℝ) ^ e := by
      field_simp
    rw [hid, abs_mul, abs_of_pos hscale]
    exact mul_le_mul_of_nonneg_right hnearest hscale.le
  have hrelative : (1 / 2 : ℝ) * (2 : ℝ) ^ e ≤
      (2 : ℝ) ^ (-(b : ℤ)) * |x| := by
    have hid : (1 / 2 : ℝ) * (2 : ℝ) ^ e =
        (2 : ℝ) ^ (-(b : ℤ)) * (2 : ℝ) ^ k := by
      calc
        (1 / 2 : ℝ) * (2 : ℝ) ^ e = (2 : ℝ) ^ (-1 : ℤ) * (2 : ℝ) ^ e := by norm_num
        _ = (2 : ℝ) ^ ((-1 : ℤ) + e) :=
          (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) _ _).symm
        _ = (2 : ℝ) ^ (-(b : ℤ) + k) := by
          congr 1
          dsimp [e]
          omega
        _ = _ := zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) _ _
    rw [hid]
    exact mul_le_mul_of_nonneg_left hbinade.1 (by positivity)
  constructor
  · rw [hround]
    split_ifs with hc
    · simpa only [fitsPrecision] using carry_fitsPrecision b hb m hmBound
    · change m.natAbs < 2 ^ b
      exact_mod_cast (lt_of_not_ge hc)
  · rw [hvalue]
    exact herror.trans hrelative

theorem primitiveRoundingCorrect : PrimitiveRoundingCorrect := by
  exact roundBits_correct

end SchurFormal
