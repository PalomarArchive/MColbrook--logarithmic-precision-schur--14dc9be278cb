module

public import Schur.QRStructure
public import Mathlib.Tactic

public section

namespace SchurFormal

theorem qrColumn_lowerMask {n : ℕ} (t : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (j : Fin n) :
    qrColumn (qrLowerMask t A) j =
      qrCoordinateMask (fun i => ¬(j.val < t ∧ j.val < i.val)) (qrColumn A j) := by
  classical
  ext i
  by_cases hjt : j.val < t <;> by_cases hji : j < i <;>
    simp [qrColumn, qrLowerMask, qrCoordinateMask, hjt, hji]

theorem qrLowerMask_column_error {n : ℕ} (t : ℕ)
    (A B : Matrix (Fin n) (Fin n) ℂ) (hB : qrTriangularThrough B t) (j : Fin n) :
    ‖qrColumn (qrLowerMask t A - B) j‖ ≤ ‖qrColumn (A - B) j‖ := by
  classical
  rw [qrColumn_sub, qrColumn_lowerMask, qrColumn_sub]
  apply qrCoordinateMask_error
  intro i hi
  have h : j.val < t ∧ j.val < i.val := Classical.not_not.mp hi
  exact hB i j h.1 h.2

@[expose] noncomputable def qrCurrentReflector {n : ℕ} (k : Fin n)
    (R : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  householderMatrix (householderUnitVector (PiLp.single 2 k (1 : ℂ))
    (qrTailPart k (qrColumn R k)))

@[expose] noncomputable def qrRoundedRStep (b : ℕ) {n : ℕ} (k : Fin n)
    (R : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  qrLowerMask (k.val + 1)
    (qrRoundedHouseholderMatrixApply b k (qrTailPart k (qrColumn R k)) R)

theorem qrCurrentReflector_unitary {n : ℕ} (k : Fin n)
    (R : Matrix (Fin n) (Fin n) ℂ) :
    qrCurrentReflector k R ∈ Matrix.unitaryGroup (Fin n) ℂ :=
  householderMatrix_unitary _

theorem qrRoundedRStep_triangularThrough (b : ℕ) {n : ℕ} (k : Fin n)
    (R : Matrix (Fin n) (Fin n) ℂ) :
    qrTriangularThrough (qrRoundedRStep b k R) (k.val + 1) :=
  qrLowerMask_triangularThrough _ _

theorem qrRoundedRStep_error (b : ℕ) (hb : 2 ≤ b) {n : ℕ} (k : Fin n)
    (R : Matrix (Fin n) (Fin n) ℂ) (hR : qrTriangularThrough R k.val)
    (hsmall : (n : ℝ) * roundingUnit b ≤ 1 / 1024) :
    spectralNorm (qrRoundedRStep b k R - qrCurrentReflector k R * R) ≤
      4096 * (n : ℝ) ^ 2 * roundingUnit b * spectralNorm R := by
  let x := qrTailPart k (qrColumn R k)
  let A := qrRoundedHouseholderMatrixApply b k x R
  let B := qrCurrentReflector k R * R
  have hB : qrTriangularThrough B (k.val + 1) := qrExactStep_triangularThrough k R hR
  have hu := (roundingUnit_pos b).le
  have hRnorm := spectralNorm_nonneg R
  have hcolumn : ∀ j, ‖qrColumn (qrRoundedRStep b k R - B) j‖ ≤
      4096 * (n : ℝ) * roundingUnit b * spectralNorm R := by
    intro j
    have hmask := qrLowerMask_column_error (k.val + 1) A B hB j
    have h := qrRoundedHouseholderApply_error b hb k x (qrColumn R j) hsmall
    have hweighted := mul_le_mul_of_nonneg_left (qrColumn_norm_le_spectralNorm R j)
      (by positivity : 0 ≤ 4096 * (n : ℝ) * roundingUnit b)
    have he : ‖qrColumn (A - B) j‖ ≤ 4096 * (n : ℝ) * roundingUnit b * spectralNorm R := by
      have hid : qrColumn (A - B) j = qrRoundedHouseholderApply b k x (qrColumn R j) -
          exactHouseholder (householderUnitVector (PiLp.single 2 k (1 : ℂ)) x) (qrColumn R j) := by
        simp only [A, B, qrCurrentReflector, x, qrColumn_sub,
          qrColumn_roundedHouseholderMatrixApply, qrColumn_householder_mul]
      rw [hid]
      exact h.trans hweighted
    exact hmask.trans he
  have h := spectralNorm_le_card_mul_column_bound (qrRoundedRStep b k R - B)
    (4096 * (n : ℝ) * roundingUnit b * spectralNorm R) (by positivity) hcolumn
  change spectralNorm (qrRoundedRStep b k R - B) ≤ _
  nlinarith

theorem qrRoundedRStep_kernel_bound (b : ℕ) (hb : 2 ≤ b) {n : ℕ} (k : Fin n)
    (R : Matrix (Fin n) (Fin n) ℂ) (hR : qrTriangularThrough R k.val)
    (hkernel : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b ≤ 1 / 4) :
    spectralNorm (qrRoundedRStep b k R - qrCurrentReflector k R * R) ≤
      8192 * (n : ℝ) ^ 2 * roundingUnit b * spectralNorm R := by
  have hn : 1 ≤ n := by have h := k.isLt; omega
  have he := qrRoundedRStep_error b hb k R hR (qrKernel_roundingUnit_small b n hn hkernel)
  have hu := (roundingUnit_pos b).le
  have hRnorm := spectralNorm_nonneg R
  have hnonneg : 0 ≤ (n : ℝ) ^ 2 * roundingUnit b * spectralNorm R := by positivity
  nlinarith

end SchurFormal
