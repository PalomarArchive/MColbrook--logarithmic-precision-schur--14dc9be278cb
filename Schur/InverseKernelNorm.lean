module

public import Schur.TriangularSolve
public import Schur.FrobeniusMask
public import Mathlib.Tactic

public section

namespace SchurFormal

open WithLp
open scoped Matrix

@[expose] noncomputable def inverseVectorize {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n × Fin n) := toLp 2 (fun p => A p.1 p.2)

theorem inverseFrobenius_eq_vectorNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    matrixFrobeniusNorm A = ‖inverseVectorize A‖ := by
  rw [matrixFrobeniusNorm_eq_entry_sum, EuclideanSpace.norm_eq]
  congr 1
  simp [inverseVectorize, Fintype.sum_prod_type]

theorem inverseFrobenius_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    matrixFrobeniusNorm (A + B) ≤ matrixFrobeniusNorm A + matrixFrobeniusNorm B := by
  simp only [inverseFrobenius_eq_vectorNorm]
  have hid : inverseVectorize (A + B) = inverseVectorize A + inverseVectorize B := by
    ext p
    rfl
  rw [hid]
  exact norm_add_le _ _

theorem inverseFrobenius_component_scaled {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ)
    (c : ℝ) (hc : 0 ≤ c) (he : ∀ i j, ‖A i j‖ ≤ c * ‖B i j‖) :
    matrixFrobeniusNorm A ≤ c * matrixFrobeniusNorm B := by
  simp only [inverseFrobenius_eq_vectorNorm]
  have hs : ‖inverseVectorize A‖ ^ 2 ≤ (c * ‖inverseVectorize B‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    change ‖A p.1 p.2‖ ^ 2 ≤ c ^ 2 * ‖B p.1 p.2‖ ^ 2
    simpa only [mul_pow] using
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mpr (he p.1 p.2)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp hs

theorem inverseColumn_mul_norm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    ‖qrColumn (A * B) j‖ ≤ spectralNorm A * ‖qrColumn B j‖ := by
  have h := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A).le_opNorm (qrColumn B j)
  have hid : qrColumn (A * B) j = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A (qrColumn B j) := by
    ext i
    simp [qrColumn, Matrix.toEuclideanCLM_toLp, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  rw [hid]
  simpa only [← spectralNorm_eq_opNorm] using h

theorem inverseFrobenius_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    matrixFrobeniusNorm (A * B) ≤ matrixFrobeniusNorm A * matrixFrobeniusNorm B := by
  have hA := spectralNorm_nonneg A
  have hsum : (∑ j, ‖qrColumn (A * B) j‖ ^ 2) ≤
      spectralNorm A ^ 2 * ∑ j, ‖qrColumn B j‖ ^ 2 := by
    calc
      _ ≤ ∑ j, (spectralNorm A * ‖qrColumn B j‖) ^ 2 := by
        apply Finset.sum_le_sum
        intro j hj
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA (norm_nonneg _))).mpr
          (inverseColumn_mul_norm A B j)
      _ = _ := by simp only [mul_pow, Finset.mul_sum]
  calc
    _ ≤ Real.sqrt (spectralNorm A ^ 2 * ∑ j, ‖qrColumn B j‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = spectralNorm A * matrixFrobeniusNorm B := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, abs_of_nonneg hA]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_right (spectralNorm_le_matrixFrobeniusNorm A)
      (matrixFrobeniusNorm_nonneg B)

@[expose] noncomputable def inverseAbsMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ := fun i j => (‖A i j‖ : ℂ)

theorem inverseAbsMatrix_frobenius {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    matrixFrobeniusNorm (inverseAbsMatrix A) = matrixFrobeniusNorm A := by
  simp [matrixFrobeniusNorm_eq_entry_sum, inverseAbsMatrix, Complex.norm_real]

theorem inverseAbsProduct_entry_norm {n : ℕ} (V R X : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖(inverseAbsMatrix V + inverseAbsMatrix R * inverseAbsMatrix X) i j‖ =
      ‖V i j‖ + ∑ k, ‖R i k‖ * ‖X k j‖ := by
  have hid : (inverseAbsMatrix V + inverseAbsMatrix R * inverseAbsMatrix X) i j =
      ((‖V i j‖ + ∑ k, ‖R i k‖ * ‖X k j‖ : ℝ) : ℂ) := by
    simp only [inverseAbsMatrix, Matrix.add_apply, Matrix.mul_apply]
    norm_cast
  rw [hid, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  positivity

theorem inverseResidualNorm {n : ℕ} (hn : 1 ≤ n)
    (E V R X : Matrix (Fin n) (Fin n) ℂ) (c : ℝ) (hc : 0 ≤ c)
    (he : ∀ i j, ‖E i j‖ ≤ c * (‖V i j‖ + ∑ k, ‖R i k‖ * ‖X k j‖)) :
    spectralNorm E ≤ c * (n : ℝ) * (spectralNorm V + spectralNorm R * spectralNorm X) := by
  let N := inverseAbsMatrix V + inverseAbsMatrix R * inverseAbsMatrix X
  have hcomponent : ∀ i j, ‖E i j‖ ≤ c * ‖N i j‖ := by
    intro i j
    rw [inverseAbsProduct_entry_norm]
    exact he i j
  have hE := inverseFrobenius_component_scaled E N c hc hcomponent
  have hN : matrixFrobeniusNorm N ≤ matrixFrobeniusNorm V +
      matrixFrobeniusNorm R * matrixFrobeniusNorm X := by
    have ha := inverseFrobenius_add_le (inverseAbsMatrix V) (inverseAbsMatrix R * inverseAbsMatrix X)
    have hm := inverseFrobenius_mul_le (inverseAbsMatrix R) (inverseAbsMatrix X)
    simp only [inverseAbsMatrix_frobenius] at ha hm
    change matrixFrobeniusNorm N ≤ _
    linarith
  have hV := matrixFrobeniusNorm_le_sqrt_card_mul_spectralNorm V
  have hR := matrixFrobeniusNorm_le_sqrt_card_mul_spectralNorm R
  have hX := matrixFrobeniusNorm_le_sqrt_card_mul_spectralNorm X
  have hprod : matrixFrobeniusNorm R * matrixFrobeniusNorm X ≤
      (n : ℝ) * (spectralNorm R * spectralNorm X) := by
    calc
      _ ≤ (Real.sqrt (n : ℝ) * spectralNorm R) * (Real.sqrt (n : ℝ) * spectralNorm X) :=
        mul_le_mul hR hX (matrixFrobeniusNorm_nonneg X)
          (mul_nonneg (Real.sqrt_nonneg _) (spectralNorm_nonneg R))
      _ = _ := by
        rw [show (Real.sqrt (n : ℝ) * spectralNorm R) * (Real.sqrt (n : ℝ) * spectralNorm X) =
          Real.sqrt (n : ℝ) ^ 2 * (spectralNorm R * spectralNorm X) by ring,
          Real.sq_sqrt (Nat.cast_nonneg n)]
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hroot : Real.sqrt (n : ℝ) ≤ n := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (Nat.cast_nonneg n)).mp
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]
    nlinarith [mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr hnreal)]
  have hVfinal : matrixFrobeniusNorm V ≤ (n : ℝ) * spectralNorm V :=
    hV.trans (mul_le_mul_of_nonneg_right hroot (spectralNorm_nonneg V))
  have hNfinal : matrixFrobeniusNorm N ≤
      (n : ℝ) * (spectralNorm V + spectralNorm R * spectralNorm X) := by
    nlinarith [hN, hVfinal, hprod]
  have ht := (spectralNorm_le_matrixFrobeniusNorm E).trans
    (hE.trans (mul_le_mul_of_nonneg_left hNfinal hc))
  simpa only [mul_assoc] using ht

theorem inverseTriangularMatrix_norm_residual (b : ℕ) (hb : 2 ≤ b) (n : ℕ) (hn : 1 ≤ n)
    (R V : Matrix (Fin n) (Fin n) ℂ)
    (htri : ∀ i j : Fin n, j < i → R i j = 0) (hdiag : ∀ i : Fin n, R i i ≠ 0)
    (hsmall : (n : ℝ) * roundingUnit b ≤ 1 / 1024) :
    spectralNorm (R * inverseTriangularMatrix b n R V - V) ≤
      64 * (n : ℝ) ^ 2 * roundingUnit b *
        (spectralNorm V + spectralNorm R * spectralNorm (inverseTriangularMatrix b n R V)) := by
  let X := inverseTriangularMatrix b n R V
  have hu := (roundingUnit_pos b).le
  have he := inverseResidualNorm hn (R * X - V) V R X (64 * (n : ℝ) * roundingUnit b)
    (by positivity) (inverseTriangularMatrix_entry_residual b hb n hn R V htri hdiag hsmall)
  change spectralNorm (R * X - V) ≤ _
  nlinarith

end SchurFormal
