module

public import Schur.QRHouseholder
public import Mathlib.Tactic

/-! Backward stability and full basis completion for the concrete square
Householder kernel. The returned basis is the adjoint of the stored left
transform. The rectangular padding and machine-code refinements are separate. -/

public section

namespace SchurFormal

theorem qrHouseholder_exactBasis_unitary (b : ℕ) {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) ℂ) :
    (qrHouseholderProducts b Y n).conjTranspose ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  have h := Matrix.mem_unitaryGroup_iff'.mp (qrHouseholderProducts_unitary b Y n)
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose] using h

theorem qrHouseholder_basis_error (b : ℕ) (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (Y : Matrix (Fin n) (Fin n) ℂ)
    (hkernel : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b ≤ 1 / 4) :
    spectralNorm (qrHouseholderQ b Y - (qrHouseholderProducts b Y n).conjTranspose) ≤
      8192 * (n : ℝ) ^ 3 * roundingUnit b := by
  rw [qrHouseholderQ, ← Matrix.conjTranspose_sub, spectralNorm_conjTranspose]
  exact qrHouseholderU_error b hb hn Y hkernel

theorem qrHouseholder_backward_error (b : ℕ) (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (Y : Matrix (Fin n) (Fin n) ℂ)
    (hkernel : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b ≤ 1 / 4) :
    spectralNorm ((qrHouseholderProducts b Y n).conjTranspose * qrHouseholderR b Y - Y) ≤
      8192 * (n : ℝ) ^ 3 * roundingUnit b * spectralNorm Y := by
  let U := qrHouseholderProducts b Y n
  have hleft : U.conjTranspose * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (qrHouseholderProducts_unitary b Y n)
  have hid : U.conjTranspose * (qrHouseholderR b Y - U * Y) =
      U.conjTranspose * qrHouseholderR b Y - Y := by
    rw [mul_sub, ← mul_assoc, hleft, one_mul]
  change spectralNorm (U.conjTranspose * qrHouseholderR b Y - Y) ≤ _
  rw [← hid, spectralNorm_unitary_mul _ _ (qrHouseholder_exactBasis_unitary b Y)]
  exact qrHouseholderR_error b hb hn Y hkernel

theorem qrHouseholder_backward_stable (b : ℕ) (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (Y : Matrix (Fin n) (Fin n) ℂ)
    (hkernel : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b ≤ 1 / 4) :
    ∃ Z Δ : Matrix (Fin n) (Fin n) ℂ,
      Z ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ Y + Δ = Z * qrHouseholderR b Y ∧
      spectralNorm (qrHouseholderQ b Y - Z) ≤ 8192 * (n : ℝ) ^ 3 * roundingUnit b ∧
      spectralNorm Δ ≤ 8192 * (n : ℝ) ^ 3 * roundingUnit b * spectralNorm Y ∧
      (∀ i j : Fin n, j.val < i.val → qrHouseholderR b Y i j = 0) := by
  let Z := (qrHouseholderProducts b Y n).conjTranspose
  refine ⟨Z, Z * qrHouseholderR b Y - Y, qrHouseholder_exactBasis_unitary b Y, ?_,
    qrHouseholder_basis_error b hb hn Y hkernel, qrHouseholder_backward_error b hb hn Y hkernel, ?_⟩
  · abel
  · exact qrHouseholderR_upperTriangular b Y

theorem qrHouseholder_coefficient_le_C0 (b n : ℕ) (hn : 1 ≤ n) :
    8192 * (n : ℝ) ^ 3 * roundingUnit b ≤ (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b := by
  have hu := (roundingUnit_pos b).le
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 6 :=
    pow_le_pow_right₀ hnreal (by decide : 3 ≤ 6)
  have hweighted := mul_le_mul_of_nonneg_right hpow hu
  have hnonneg : 0 ≤ (n : ℝ) ^ 6 * roundingUnit b := by positivity
  norm_num only [pow_succ, pow_zero, one_mul]
  nlinarith

theorem qrHouseholder_kernel_C0 (b : ℕ) (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (Y : Matrix (Fin n) (Fin n) ℂ)
    (hkernel : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b ≤ 1 / 4) :
    ∃ Z Δ : Matrix (Fin n) (Fin n) ℂ,
      Z ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ Y + Δ = Z * qrHouseholderR b Y ∧
      spectralNorm (qrHouseholderQ b Y - Z) ≤ (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b ∧
      spectralNorm Δ ≤ (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b * spectralNorm Y ∧
      (∀ i j : Fin n, j.val < i.val → qrHouseholderR b Y i j = 0) := by
  rcases qrHouseholder_backward_stable b hb hn Y hkernel with ⟨Z, Δ, hZ, hf, hQ, hΔ, htri⟩
  have hcoeff := qrHouseholder_coefficient_le_C0 b n hn
  exact ⟨Z, Δ, hZ, hf, hQ.trans hcoeff,
    hΔ.trans (mul_le_mul_of_nonneg_right hcoeff (spectralNorm_nonneg Y)), htri⟩

end SchurFormal
