module

public import Schur.DotProduct
public import Schur.MatrixRounding

/-! A classical rounded square matrix product and its common kernel bound.
The proof uses coarse entry estimates, retaining the fixed coefficient 2^20. -/

public section

namespace SchurFormal

@[expose] noncomputable def roundedMatrixMul {n : ℕ} (b : ℕ)
    (A B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => roundedDot b (List.ofFn (fun k : Fin n => (A i k, B k j)))

theorem matrixDotWeight_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (i j : Fin n) :
    (∑ k, ‖A i k‖ * ‖B k j‖) ≤ (n : ℝ) * spectralNorm A * spectralNorm B := by
  calc
    _ ≤ ∑ _k : Fin n, spectralNorm A * spectralNorm B := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul (norm_entry_le_spectralNorm A i k)
        (norm_entry_le_spectralNorm B k j) (norm_nonneg _) (spectralNorm_nonneg A)
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem roundedMatrixMul_entry_error {n : ℕ} (b : ℕ) (hb : 2 ≤ b)
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (hsmall : (n : ℝ) * roundingUnit b ≤ 1 / 4) (i j : Fin n) :
    ‖(roundedMatrixMul b A B - A * B) i j‖ ≤
      16 * (n : ℝ) ^ 2 * roundingUnit b * spectralNorm A * spectralNorm B := by
  have h := roundedDot_ofFn_error b hb (fun k : Fin n => (A i k, B k j)) hsmall
  have hS := matrixDotWeight_le A B i j
  have hcoef : 0 ≤ 16 * (n : ℝ) * roundingUnit b := by
    exact mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) (roundingUnit_pos b).le
  have h' := h.trans (mul_le_mul_of_nonneg_left hS hcoef)
  change ‖roundedDot b (List.ofFn (fun k : Fin n => (A i k, B k j))) -
    ∑ k, A i k * B k j‖ ≤ _
  convert h' using 1 <;> ring

theorem roundedMatrixMul_error {n : ℕ} (b : ℕ) (hb : 2 ≤ b)
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (hsmall : (n : ℝ) * roundingUnit b ≤ 1 / 4) :
    spectralNorm (roundedMatrixMul b A B - A * B) ≤
      16 * (n : ℝ) ^ 4 * roundingUnit b * spectralNorm A * spectralNorm B := by
  have hM : 0 ≤ 16 * (n : ℝ) ^ 2 * roundingUnit b * spectralNorm A * spectralNorm B := by
    have hA := spectralNorm_nonneg A
    have hB := spectralNorm_nonneg B
    have hu := (roundingUnit_pos b).le
    positivity
  have h := spectralNorm_le_card_sq_mul (roundedMatrixMul b A B - A * B)
    (16 * (n : ℝ) ^ 2 * roundingUnit b * spectralNorm A * spectralNorm B) hM
    (roundedMatrixMul_entry_error b hb A B hsmall)
  convert h using 1 <;> ring

theorem dimension_fourth_le_kernel_power (n : ℕ) (hn : 1 ≤ n) :
    16 * (n : ℝ) ^ 4 ≤ (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 := by
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hn2 : 1 ≤ (n : ℝ) ^ 2 := by nlinarith [sq_nonneg ((n : ℝ) - 1)]
  have h46 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 6 := by
    have h := mul_nonneg (pow_nonneg hn0 4) (sub_nonneg.mpr hn2)
    nlinarith
  have h6 : 0 ≤ (n : ℝ) ^ 6 := by positivity
  norm_num
  nlinarith [h46, h6]

/-- The fixed common smallness condition implies the dot-product condition. -/
theorem kernel_smallness_implies_dot_smallness (n : ℕ) (hn : 1 ≤ n) (b : ℕ)
    (hq : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b ≤ 1 / 4) :
    (n : ℝ) * roundingUnit b ≤ 1 / 4 := by
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h12 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have h := mul_nonneg (by positivity : 0 ≤ (n : ℝ)) (sub_nonneg.mpr hnR)
    nlinarith
  have hc := h12.trans (dimension_square_le_kernel_power n hn)
  exact (mul_le_mul_of_nonneg_right hc (roundingUnit_pos b).le).trans hq

/-- The multiplication row of the common C0=2^20 bound. -/
theorem matrixMultiplicationKernelBound {n : ℕ} (hn : 1 ≤ n) (b : ℕ) (hb : 2 ≤ b)
    (A B : Matrix (Fin n) (Fin n) ℂ)
    (hq : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b ≤ 1 / 4) :
    spectralNorm (roundedMatrixMul b A B - A * B) ≤
      (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b * spectralNorm A * spectralNorm B := by
  have h := roundedMatrixMul_error b hb A B (kernel_smallness_implies_dot_smallness n hn b hq)
  have hc := dimension_fourth_le_kernel_power n hn
  have hA := spectralNorm_nonneg A
  have hB := spectralNorm_nonneg B
  have hu := (roundingUnit_pos b).le
  exact h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hu) hA) hB)

end SchurFormal
