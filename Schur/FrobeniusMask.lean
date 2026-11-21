module

public import Schur.QRMatrixColumns
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The sharp Frobenius and entry-mask bridge used by the global level
invariant. Column estimates are reused from QRMatrixColumns. -/

public section

open WithLp
open scoped Matrix Matrix.Norms.L2Operator

namespace SchurFormal

set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def matrixFrobeniusNorm {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) : ℝ := Real.sqrt (∑ j, ‖qrColumn A j‖ ^ 2)

theorem matrixFrobeniusNorm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ matrixFrobeniusNorm A := Real.sqrt_nonneg _

theorem matrixFrobeniusNorm_eq_entry_sum {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    matrixFrobeniusNorm A = Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) := by
  unfold matrixFrobeniusNorm
  congr 1
  simp_rw [EuclideanSpace.norm_sq_eq]
  change (∑ j, ∑ i, ‖A i j‖ ^ 2) = ∑ i, ∑ j, ‖A i j‖ ^ 2
  exact Finset.sum_comm

theorem spectralNorm_le_matrixFrobeniusNorm {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) : spectralNorm A ≤ matrixFrobeniusNorm A := by
  rw [spectralNorm_eq_opNorm]
  apply ContinuousLinearMap.opNorm_le_bound _ (matrixFrobeniusNorm_nonneg A)
  intro x
  rw [← euclideanNorm_ofLp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A x),
    Matrix.ofLp_toEuclideanCLM, euclideanNorm_eq_norm_toLp]
  have hid : (toLp 2 (A *ᵥ ofLp x) : EuclideanSpace ℂ (Fin n)) =
      ∑ j, x j • qrColumn A j := by
    ext i
    simp [qrColumn, Matrix.mulVec, dotProduct, mul_comm]
  rw [hid]
  have hxnorm : Real.sqrt (∑ j : Fin n, ‖x j‖ ^ 2) = ‖x‖ := by
    simpa using (EuclideanSpace.norm_eq x).symm
  calc
    _ ≤ ∑ j, ‖x j • qrColumn A j‖ := norm_sum_le _ _
    _ = ∑ j, ‖x j‖ * ‖qrColumn A j‖ := by simp only [norm_smul]
    _ ≤ Real.sqrt (∑ j, ‖x j‖ ^ 2) * Real.sqrt (∑ j, ‖qrColumn A j‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
    _ = _ := by rw [hxnorm]; dsimp [matrixFrobeniusNorm]; ring

theorem matrixFrobeniusNorm_le_sqrt_card_mul_column_bound {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hcolumn : ∀ j, ‖qrColumn A j‖ ≤ M) :
    matrixFrobeniusNorm A ≤ Real.sqrt (n : ℝ) * M := by
  have hsum : (∑ j, ‖qrColumn A j‖ ^ 2) ≤ (n : ℝ) * M ^ 2 := by
    calc
      _ ≤ ∑ _j : Fin n, M ^ 2 := Finset.sum_le_sum (fun j _ => by
        have ht := hcolumn j
        nlinarith [norm_nonneg (qrColumn A j)])
      _ = _ := by simp
  calc
    _ ≤ Real.sqrt ((n : ℝ) * M ^ 2) := Real.sqrt_le_sqrt hsum
    _ = _ := by rw [Real.sqrt_mul (Nat.cast_nonneg n), Real.sqrt_sq_eq_abs, abs_of_nonneg hM]

theorem spectralNorm_le_sqrt_card_mul_column_bound {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hcolumn : ∀ j, ‖qrColumn A j‖ ≤ M) :
    spectralNorm A ≤ Real.sqrt (n : ℝ) * M :=
  (spectralNorm_le_matrixFrobeniusNorm A).trans
    (matrixFrobeniusNorm_le_sqrt_card_mul_column_bound A M hM hcolumn)

theorem matrixFrobeniusNorm_le_sqrt_card_mul_spectralNorm {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) :
    matrixFrobeniusNorm A ≤ Real.sqrt (n : ℝ) * spectralNorm A :=
  matrixFrobeniusNorm_le_sqrt_card_mul_column_bound A (spectralNorm A)
    (spectralNorm_nonneg A) (qrColumn_norm_le_spectralNorm A)

@[expose] noncomputable def entryMask {n : ℕ} (keep : Fin n → Fin n → Bool)
    (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => if keep i j then A i j else 0

theorem entryMask_sub {n : ℕ} (keep : Fin n → Fin n → Bool)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    entryMask keep (A - B) = entryMask keep A - entryMask keep B := by
  ext i j
  cases h : keep i j <;> simp [entryMask, h]

theorem qrColumn_entryMask_norm_le {n : ℕ} (keep : Fin n → Fin n → Bool)
    (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    ‖qrColumn (entryMask keep A) j‖ ≤ ‖qrColumn A j‖ := by
  have he : qrColumn (entryMask keep A) j =
      qrCoordinateMask (fun i => keep i j = true) (qrColumn A j) := by
    ext i
    simp [qrColumn, entryMask, qrCoordinateMask]
  rw [he]
  exact qrCoordinateMask_norm_le _ _

theorem matrixFrobeniusNorm_entryMask_le {n : ℕ} (keep : Fin n → Fin n → Bool)
    (A : Matrix (Fin n) (Fin n) ℂ) : matrixFrobeniusNorm (entryMask keep A) ≤ matrixFrobeniusNorm A := by
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro j _
  have ht := qrColumn_entryMask_norm_le keep A j
  nlinarith [norm_nonneg (qrColumn (entryMask keep A) j), norm_nonneg (qrColumn A j)]

/-- Arbitrary zero-one entry masks cost exactly the square-root dimension factor. -/
theorem spectralNorm_entryMask_le_sqrt_card_mul {n : ℕ} (keep : Fin n → Fin n → Bool)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    spectralNorm (entryMask keep A) ≤ Real.sqrt (n : ℝ) * spectralNorm A :=
  (spectralNorm_le_matrixFrobeniusNorm _).trans
    ((matrixFrobeniusNorm_entryMask_le keep A).trans
      (matrixFrobeniusNorm_le_sqrt_card_mul_spectralNorm A))

theorem spectralNorm_entryMask_error {n : ℕ} (keep : Fin n → Fin n → Bool)
    (A X : Matrix (Fin n) (Fin n) ℂ) (hX : entryMask keep X = X) :
    spectralNorm (entryMask keep A - X) ≤ Real.sqrt (n : ℝ) * spectralNorm (A - X) := by
  have ht := spectralNorm_entryMask_le_sqrt_card_mul keep (A - X)
  simpa only [entryMask_sub, hX] using ht

end SchurFormal
