module

public import Schur.SamplerRoundedPi
public import Schur.ExactRepresentation
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

/-! The actual rounded angular multiplication and its Taylor domain. -/

public section

namespace SchurFormal

@[expose] noncomputable def samplerAngle (b J : ℕ) (angular : ℝ) : ℝ :=
  qrRoundReal b (2 * samplerRoundedPi b J * angular)

theorem samplerAngle_stored (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (angular : ℝ) :
    qrRoundReal b (samplerAngle b J angular) = samplerAngle b J angular := by
  exact roundBits_value_idempotent b hb _

theorem samplerAngle_bounds (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (angular : ℝ)
    (ha0 : 0 ≤ angular) (ha1 : angular ≤ 1) (hu : roundingUnit b ≤ 1 / 64)
    (hsmall : (J : ℝ) * roundingUnit b ≤ 1 / 64)
    (hsmall2 : (J : ℝ) ^ 2 * roundingUnit b ≤ 1 / 64)
    (hpi : 4096 * ((J : ℝ) + 1) ^ 2 * roundingUnit b + 20 * (1 / 25 : ℝ) ^ J ≤ 1 / 8) :
    |samplerAngle b J angular| ≤ 7 ∧
      |samplerAngle b J angular - 2 * Real.pi * angular| ≤
        7 * roundingUnit b + 2 *
          (4096 * ((J : ℝ) + 1) ^ 2 * roundingUnit b + 20 * (1 / 25 : ℝ) ^ J) := by
  let E := 4096 * ((J : ℝ) + 1) ^ 2 * roundingUnit b + 20 * (1 / 25 : ℝ) ^ J
  let P := samplerRoundedPi b J
  let D := 2 * P * angular
  have hu0 := (roundingUnit_pos b).le
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have heP : |P - Real.pi| ≤ E := samplerRoundedPi_error b hb J hu hsmall hsmall2
  have hnP : |P| ≤ 10 / 3 := by
    have ht := abs_add_le (P - Real.pi) Real.pi
    rw [sub_add_cancel, abs_of_pos Real.pi_pos] at ht
    have hpibound := Real.pi_lt_d2
    dsimp [E] at *
    linarith
  have ha : |angular| ≤ 1 := by rw [abs_of_nonneg ha0]; exact ha1
  have hnD : |D| ≤ 20 / 3 := by
    dsimp [D]
    rw [abs_mul, abs_mul]
    norm_num
    have h := mul_le_mul hnP ha (abs_nonneg angular) (by norm_num : (0 : ℝ) ≤ 10 / 3)
    linarith
  have hr : |qrRoundReal b D - D| ≤ 7 * roundingUnit b := by
    exact (qrRoundReal_error b hb D).trans
      (by have h := mul_le_mul_of_nonneg_left hnD hu0; nlinarith)
  have hn : |qrRoundReal b D| ≤ 7 := by
    have ht := abs_add_le (qrRoundReal b D - D) D
    rw [sub_add_cancel] at ht
    linarith
  have heD : |D - 2 * Real.pi * angular| ≤ 2 * E := by
    have hid : D - 2 * Real.pi * angular = 2 * ((P - Real.pi) * angular) := by dsimp [D]; ring
    rw [hid, abs_mul, abs_mul]
    norm_num
    have h := mul_le_mul heP ha (abs_nonneg _) hE
    linarith
  refine ⟨hn, ?_⟩
  have ht := abs_sub_le (qrRoundReal b D) D (2 * Real.pi * angular)
  change |qrRoundReal b D - 2 * Real.pi * angular| ≤ _
  linarith

end SchurFormal
