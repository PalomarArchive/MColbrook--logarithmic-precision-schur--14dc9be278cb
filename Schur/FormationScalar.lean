module

public import Schur.HouseholderNorm
public import Schur.ExactRepresentation
public import Mathlib.Tactic

/-! Scalar square-root/denominator estimates for regularisation formation. -/

public section
namespace SchurFormal

@[expose] noncomputable def formationRoot (b n : ℕ) : ℝ :=
  qrRoundReal b (Real.sqrt (n : ℝ))

theorem formationRoot_bounds (b : ℕ) (hb : 2 ≤ b) (n : ℕ) (hn : 1 ≤ n) :
    1 ≤ Real.sqrt (n : ℝ) ∧ 0 < formationRoot b n ∧
      1 / formationRoot b n ≤ 2 / Real.sqrt (n : ℝ) ∧
      |1 / formationRoot b n - 1 / Real.sqrt (n : ℝ)| ≤
        2 * roundingUnit b / Real.sqrt (n : ℝ) := by
  let s := Real.sqrt (n : ℝ)
  let r := formationRoot b n
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs1 : 1 ≤ s := by
    have h := Real.sqrt_le_sqrt hnR
    simpa only [Real.sqrt_one] using h
  have hs : 0 < s := by linarith
  have hu := (roundingUnit_pos b).le
  have huq := roundingUnit_le_quarter b hb
  have he : |r - s| ≤ roundingUnit b * s := by
    simpa only [r, formationRoot, s, abs_of_nonneg (Real.sqrt_nonneg _)] using
      qrRoundReal_error b hb (Real.sqrt (n : ℝ))
  have hrhalf : s ≤ 2 * r := by
    have hlow := (abs_le.mp he).1
    have hw := mul_le_mul_of_nonneg_right huq hs.le
    nlinarith
  have hr : 0 < r := by linarith
  have hinv : 1 / r ≤ 2 / s := by
    apply (div_le_div_iff₀ hr hs).mpr
    nlinarith
  have hid : 1 / r - 1 / s = (s - r) / (r * s) := by field_simp <;> ring
  have hrec : |1 / r - 1 / s| ≤ 2 * roundingUnit b / s := by
    rw [hid, abs_div, abs_of_pos (mul_pos hr hs)]
    apply (div_le_iff₀ (mul_pos hr hs)).mpr
    have hnum : |s - r| ≤ roundingUnit b * s := by simpa only [abs_sub_comm] using he
    have hw := mul_le_mul_of_nonneg_left hrhalf hu
    have heq : (2 * roundingUnit b / s) * (r * s) = 2 * roundingUnit b * r := by field_simp
    rw [heq]
    nlinarith
  exact ⟨hs1, hr, hinv, hrec⟩

theorem formationOrder_exact (b : ℕ) (hb : 2 ≤ b) (n : ℕ) (hn : 1 ≤ n)
    (hsmall : (n : ℝ) ^ 2 * roundingUnit b ≤ 1 / 4) :
    realValue (roundBits b (n : ℝ)) = (n : ℝ) := by
  have hs : (n : ℝ) ^ 2 / (2 : ℝ) ^ b ≤ 1 / 4 := by
    simpa only [roundingUnit, zpow_neg, zpow_natCast, div_eq_mul_inv] using hsmall
  have hp : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
  have hbound := (div_le_iff₀ hp).mp hs
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hreal : (n : ℝ) < (2 : ℝ) ^ b := by nlinarith
  have hfit : (n : ℤ).natAbs < 2 ^ b := by
    simp only [Int.natAbs_natCast]
    exact_mod_cast hreal
  simpa only [Int.cast_natCast] using roundBits_exact_integer b hb (n : ℤ) hfit

end SchurFormal
