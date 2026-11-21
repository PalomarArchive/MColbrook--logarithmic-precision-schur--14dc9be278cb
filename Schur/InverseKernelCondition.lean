module

public import Schur.QRBackward
public import Schur.ResolventPerturbation
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Tactic

public section

namespace SchurFormal

theorem inverseUnitary_isUnit {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : IsUnit U := by
  have hl : U.conjTranspose * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hr : U * U.conjTranspose = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  exact ⟨⟨U, U.conjTranspose, hr, hl⟩, rfl⟩

theorem inverseCondition_ge_one {n : ℕ} (hn : 1 ≤ n)
    (Y : Matrix (Fin n) (Fin n) ℂ) (hY : IsUnit Y) :
    1 ≤ spectralNorm Y * spectralNorm Y⁻¹ := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hYY : Y * Y⁻¹ = 1 := Y.mul_nonsing_inv (Y.isUnit_iff_isUnit_det.mp hY)
  have h := spectralNorm_mul_le Y Y⁻¹
  simpa only [hYY, spectralNorm_one] using h

theorem inverseCondition_smallness (b n : ℕ) (hn : 1 ≤ n) (κ : ℝ) (hκ : 1 ≤ κ)
    (hkernel : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b * κ ≤ 1 / 4) :
    (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b ≤ 1 / 4 ∧
      8192 * (n : ℝ) ^ 3 * roundingUnit b * κ ≤ 1 / 512 ∧
      32768 * (n : ℝ) ^ 3 * roundingUnit b * κ ≤ 1 / 128 ∧
      8192 * (n : ℝ) ^ 3 * roundingUnit b ≤ 1 / 512 ∧
      32768 * (n : ℝ) ^ 3 * roundingUnit b ≤ 1 / 128 := by
  have hu := (roundingUnit_pos b).le
  have hκ0 : 0 ≤ κ := by linarith
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hq := mul_le_mul_of_nonneg_left hκ
    (by positivity : 0 ≤ (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b)
  have hplain : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b ≤ 1 / 4 := by
    nlinarith
  have hpow : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 6 :=
    pow_le_pow_right₀ hnreal (by decide : 3 ≤ 6)
  have hw := mul_le_mul_of_nonneg_right hpow (mul_nonneg hu hκ0)
  have heta : 8192 * (n : ℝ) ^ 3 * roundingUnit b * κ ≤ 1 / 512 := by
    norm_num only [pow_succ, pow_zero, one_mul] at hkernel
    nlinarith
  have ha : 32768 * (n : ℝ) ^ 3 * roundingUnit b * κ ≤ 1 / 128 := by nlinarith
  have hetam := mul_le_mul_of_nonneg_left hκ
    (by positivity : 0 ≤ 8192 * (n : ℝ) ^ 3 * roundingUnit b)
  have ham := mul_le_mul_of_nonneg_left hκ
    (by positivity : 0 ≤ 32768 * (n : ℝ) ^ 3 * roundingUnit b)
  exact ⟨hplain, heta, ha, by nlinarith, by nlinarith⟩

theorem inverseUpperTriangular_diag_nonzero {n : ℕ} (R : Matrix (Fin n) (Fin n) ℂ)
    (hR : IsUnit R) (htri : ∀ i j : Fin n, j < i → R i j = 0) :
    ∀ i : Fin n, R i i ≠ 0 := by
  have hdet : R.det ≠ 0 := isUnit_iff_ne_zero.mp (R.isUnit_iff_isUnit_det.mp hR)
  have hupper : R.IsUpperTriangular := htri
  rw [Matrix.det_of_isUpperTriangular hupper] at hdet
  exact fun i => Finset.prod_ne_zero_iff.mp hdet i (Finset.mem_univ i)

theorem qrHouseholderR_isUnit (b : ℕ) (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (Y : Matrix (Fin n) (Fin n) ℂ) (hY : IsUnit Y)
    (hkernel : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b *
      (spectralNorm Y * spectralNorm Y⁻¹) ≤ 1 / 4) :
    IsUnit (qrHouseholderR b Y) := by
  let U := qrHouseholderProducts b Y n
  let R := qrHouseholderR b Y
  let W := U.conjTranspose * R
  have hκ := inverseCondition_ge_one hn Y hY
  obtain ⟨hplain, heta, _, _, _⟩ := inverseCondition_smallness b n hn _ hκ hkernel
  have hB : 0 < spectralNorm Y⁻¹ := by
    have hA0 := spectralNorm_nonneg Y
    have hB0 := spectralNorm_nonneg Y⁻¹
    nlinarith
  have hbound := qrHouseholder_backward_error b hb hn Y hplain
  have hw : spectralNorm (W - Y) ≤ 1 / (2 * spectralNorm Y⁻¹) := by
    apply (le_div_iff₀ (by positivity : 0 < 2 * spectralNorm Y⁻¹)).mpr
    have hmul := mul_le_mul_of_nonneg_right hbound hB.le
    change spectralNorm (W - Y) * spectralNorm Y⁻¹ ≤ _ at hmul
    nlinarith [hmul, heta]
  obtain ⟨hW, _⟩ := matrixNearbyInverseBound (by omega) Y W (spectralNorm Y⁻¹) hB hY le_rfl hw
  have hU := qrHouseholderProducts_unitary b Y n
  have hright : U * U.conjTranspose = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hid : U * W = R := by
    dsimp [W]
    rw [← mul_assoc, hright, one_mul]
  change IsUnit R
  rw [← hid]
  exact (inverseUnitary_isUnit U hU).mul hW

end SchurFormal
