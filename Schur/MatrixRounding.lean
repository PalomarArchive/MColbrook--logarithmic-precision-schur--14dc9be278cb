module

public import Schur.ComplexRounding
public import Schur.MatrixEntryBounds
public import Schur.NumericConstants

/-! Matrix entry rounding and addition in the specified spectral norm.
The fixed kernel coefficient remains 2^20. -/

public section

namespace SchurFormal

@[expose] noncomputable def roundMatrix {n : ℕ} (b : ℕ)
    (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => roundComplex b (A i j)

@[expose] noncomputable def roundedMatrixAdd {n : ℕ} (b : ℕ)
    (A B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  roundMatrix b (A + B)

theorem roundMatrix_error {n : ℕ} (b : ℕ) (hb : 2 ≤ b)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    spectralNorm (roundMatrix b A - A) ≤ (n : ℝ) ^ 2 * roundingUnit b * spectralNorm A := by
  have hu := (roundingUnit_pos b).le
  have h := spectralNorm_le_card_sq_mul (roundMatrix b A - A)
    (roundingUnit b * spectralNorm A) (mul_nonneg hu (spectralNorm_nonneg A))
    (fun i j => (roundComplex_error b hb (A i j)).trans
      (mul_le_mul_of_nonneg_left (norm_entry_le_spectralNorm A i j) hu))
  simpa only [mul_assoc] using h

theorem roundedMatrixAdd_error {n : ℕ} (b : ℕ) (hb : 2 ≤ b)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    spectralNorm (roundedMatrixAdd b A B - (A + B)) ≤
      (n : ℝ) ^ 2 * roundingUnit b * (spectralNorm A + spectralNorm B) := by
  exact (roundMatrix_error b hb (A + B)).trans
    (mul_le_mul_of_nonneg_left (spectralNorm_add_le A B)
      (mul_nonneg (sq_nonneg (n : ℝ)) (roundingUnit_pos b).le))

theorem dimension_square_le_kernel_power (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ 2 ≤ (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 := by
  have hnR : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h23 : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
    have h := mul_nonneg (sq_nonneg (n : ℝ)) (sub_nonneg.mpr hnR)
    nlinarith
  have h36 := dimension_cube_le_sixth (n : ℝ) hnR
  have h6 : 0 ≤ (n : ℝ) ^ 6 := by positivity
  norm_num
  nlinarith [h23, h36, h6]

/-- The matrix-addition row of the common C0=2^20 kernel bound. -/
theorem matrixAdditionKernelBound {n : ℕ} (hn : 1 ≤ n) (b : ℕ) (hb : 2 ≤ b)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    spectralNorm (roundedMatrixAdd b A B - (A + B)) ≤
      (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b *
        (spectralNorm A + spectralNorm B) := by
  have hc := dimension_square_le_kernel_power n hn
  have hu := (roundingUnit_pos b).le
  exact (roundedMatrixAdd_error b hb A B).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hu)
      (add_nonneg (spectralNorm_nonneg A) (spectralNorm_nonneg B)))

end SchurFormal
