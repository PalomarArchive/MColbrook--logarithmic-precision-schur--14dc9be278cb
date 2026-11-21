module

public import Schur.HouseholderApply
public import Schur.QRMatrixColumns
public import Schur.QRSmallness
public import Mathlib.Tactic

/-! A complete rounded left-reflector matrix application. This module
does not yet assert the structural invariant for a sequence of QR steps. -/

public section

namespace SchurFormal

open WithLp
open scoped Matrix

theorem qrColumn_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    qrColumn (A - B) j = qrColumn A j - qrColumn B j := by
  ext i
  rfl

theorem qrColumn_householder_mul {n : ℕ} (v : EuclideanSpace ℂ (Fin n))
    (Y : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    qrColumn (householderMatrix v * Y) j = exactHouseholder v (qrColumn Y j) := by
  ext i
  have h := congrFun (householderMatrix_mulVec v (qrColumn Y j)) i
  simpa [qrColumn, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col, mul_comm] using h

@[expose] noncomputable def qrRoundedHouseholderMatrixApply (b : ℕ) {n : ℕ}
    (k : Fin n) (x : EuclideanSpace ℂ (Fin n))
    (Y : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => qrRoundedHouseholderApply b k x (qrColumn Y j) i

theorem qrColumn_roundedHouseholderMatrixApply (b : ℕ) {n : ℕ} (k : Fin n)
    (x : EuclideanSpace ℂ (Fin n)) (Y : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    qrColumn (qrRoundedHouseholderMatrixApply b k x Y) j =
      qrRoundedHouseholderApply b k x (qrColumn Y j) := by
  ext i
  rfl

theorem qrRoundedHouseholderMatrixApply_error (b : ℕ) (hb : 2 ≤ b) {n : ℕ}
    (k : Fin n) (x : EuclideanSpace ℂ (Fin n)) (Y : Matrix (Fin n) (Fin n) ℂ)
    (hsmall : (n : ℝ) * roundingUnit b ≤ 1 / 1024) :
    spectralNorm (qrRoundedHouseholderMatrixApply b k x Y -
      householderMatrix (householderUnitVector (PiLp.single 2 k (1 : ℂ)) x) * Y) ≤
      4096 * (n : ℝ) ^ 2 * roundingUnit b * spectralNorm Y := by
  let H := householderMatrix (householderUnitVector (PiLp.single 2 k (1 : ℂ)) x)
  let E := qrRoundedHouseholderMatrixApply b k x Y - H * Y
  have hu : 0 ≤ roundingUnit b := (roundingUnit_pos b).le
  have hY : 0 ≤ spectralNorm Y := spectralNorm_nonneg Y
  have hcolumn : ∀ j, ‖qrColumn E j‖ ≤
      4096 * (n : ℝ) * roundingUnit b * spectralNorm Y := by
    intro j
    have h := qrRoundedHouseholderApply_error b hb k x (qrColumn Y j) hsmall
    have hw := mul_le_mul_of_nonneg_left (qrColumn_norm_le_spectralNorm Y j)
      (by positivity : 0 ≤ 4096 * (n : ℝ) * roundingUnit b)
    have hid : qrColumn E j = qrRoundedHouseholderApply b k x (qrColumn Y j) -
        exactHouseholder (householderUnitVector (PiLp.single 2 k (1 : ℂ)) x) (qrColumn Y j) := by
      simp only [E, H, qrColumn_sub, qrColumn_roundedHouseholderMatrixApply,
        qrColumn_householder_mul]
    rw [hid]
    exact h.trans hw
  have h := spectralNorm_le_card_mul_column_bound E
    (4096 * (n : ℝ) * roundingUnit b * spectralNorm Y) (by positivity) hcolumn
  change spectralNorm E ≤ _
  nlinarith [h]

theorem qrRoundedHouseholderMatrixApply_kernel_bound (b : ℕ) (hb : 2 ≤ b) {n : ℕ}
    (k : Fin n) (x : EuclideanSpace ℂ (Fin n)) (Y : Matrix (Fin n) (Fin n) ℂ)
    (hkernel : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b ≤ 1 / 4) :
    spectralNorm (qrRoundedHouseholderMatrixApply b k x Y -
      householderMatrix (householderUnitVector (PiLp.single 2 k (1 : ℂ)) x) * Y) ≤
      8192 * (n : ℝ) ^ 2 * roundingUnit b * spectralNorm Y := by
  have hn : 1 ≤ n := by have h := k.isLt; omega
  have he := qrRoundedHouseholderMatrixApply_error b hb k x Y
    (qrKernel_roundingUnit_small b n hn hkernel)
  have hu := (roundingUnit_pos b).le
  have hY := spectralNorm_nonneg Y
  have hnonneg : 0 ≤ (n : ℝ) ^ 2 * roundingUnit b * spectralNorm Y := by positivity
  nlinarith

end SchurFormal
