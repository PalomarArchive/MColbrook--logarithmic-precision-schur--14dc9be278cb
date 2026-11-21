module

public import Schur.InverseKernelCondition
public import Schur.InverseKernelNorm
public import Mathlib.Tactic

/-! Concrete QR inversion and its residual. All local numerical estimates
are supplied by the finite rounded QR and substitution kernels. -/

public section

namespace SchurFormal

@[expose] noncomputable def inverseQR (b : ℕ) {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  inverseTriangularMatrix b n (qrHouseholderR b Y) (qrHouseholderStates b Y n).2

theorem inverseQR_data_bounds (b : ℕ) (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (Y : Matrix (Fin n) (Fin n) ℂ) (hY : IsUnit Y)
    (hkernel : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b *
      (spectralNorm Y * spectralNorm Y⁻¹) ≤ 1 / 4) :
    spectralNorm (qrHouseholderStates b Y n).2 ≤ 2 ∧
      spectralNorm (qrHouseholderR b Y) ≤ 2 * spectralNorm Y := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let U := qrHouseholderProducts b Y n
  let V := (qrHouseholderStates b Y n).2
  let R := qrHouseholderR b Y
  obtain ⟨hplain, _, _, heta, _⟩ := inverseCondition_smallness b n hn _
    (inverseCondition_ge_one hn Y hY) hkernel
  have hU := qrHouseholderProducts_unitary b Y n
  have hUnorm : spectralNorm U = 1 := by
    have h := spectralNorm_unitary_mul U (1 : Matrix (Fin n) (Fin n) ℂ) hU
    simpa only [Matrix.mul_one, spectralNorm_one] using h
  have hV := qrHouseholderU_error b hb hn Y hplain
  have hR := qrHouseholderR_error b hb hn Y hplain
  have hY0 := spectralNorm_nonneg Y
  constructor
  · have ht := spectralNorm_add_le (V - U) U
    rw [sub_add_cancel, hUnorm] at ht
    change spectralNorm V ≤ _
    nlinarith
  · have ht := spectralNorm_add_le (R - U * Y) (U * Y)
    rw [sub_add_cancel, spectralNorm_unitary_mul U Y hU] at ht
    have hw := mul_le_mul_of_nonneg_right heta (spectralNorm_nonneg Y)
    change spectralNorm R ≤ _
    nlinarith

theorem inverseQR_residual (b : ℕ) (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (Y : Matrix (Fin n) (Fin n) ℂ) (hY : IsUnit Y)
    (hkernel : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b *
      (spectralNorm Y * spectralNorm Y⁻¹) ≤ 1 / 4) :
    spectralNorm (Y * inverseQR b Y - 1) ≤
      32768 * (n : ℝ) ^ 3 * roundingUnit b * (1 + spectralNorm Y * spectralNorm (inverseQR b Y)) := by
  let U := qrHouseholderProducts b Y n
  let V := (qrHouseholderStates b Y n).2
  let R := qrHouseholderR b Y
  let X := inverseQR b Y
  let E := R * X - V
  let F := V - U
  let D := R - U * Y
  have hu : 0 ≤ roundingUnit b := (roundingUnit_pos b).le
  have hY0 := spectralNorm_nonneg Y
  have hX0 := spectralNorm_nonneg X
  obtain ⟨hplain, _, _, _, _⟩ := inverseCondition_smallness b n hn _
    (inverseCondition_ge_one hn Y hY) hkernel
  have hsmall := qrKernel_roundingUnit_small b n hn hplain
  have htri : ∀ i j : Fin n, j < i → R i j = 0 := qrHouseholderR_upperTriangular b Y
  have hRunit := qrHouseholderR_isUnit b hb hn Y hY hkernel
  have hdiag := inverseUpperTriangular_diag_nonzero R hRunit htri
  have hsolve := inverseTriangularMatrix_norm_residual b hb n hn R V htri hdiag hsmall
  change spectralNorm E ≤ 64 * (n : ℝ) ^ 2 * roundingUnit b *
    (spectralNorm V + spectralNorm R * spectralNorm X) at hsolve
  obtain ⟨hVnorm, hRnorm⟩ := inverseQR_data_bounds b hb hn Y hY hkernel
  have hsolveBound : spectralNorm E ≤
      128 * (n : ℝ) ^ 2 * roundingUnit b * (1 + spectralNorm Y * spectralNorm X) := by
    have hr := mul_le_mul_of_nonneg_right hRnorm hX0
    have hinner := add_le_add hVnorm hr
    have hw := mul_le_mul_of_nonneg_left hinner
      (by positivity : 0 ≤ 64 * (n : ℝ) ^ 2 * roundingUnit b)
    nlinarith
  have hF := qrHouseholderU_error b hb hn Y hplain
  have hD := qrHouseholderR_error b hb hn Y hplain
  change spectralNorm F ≤ 8192 * (n : ℝ) ^ 3 * roundingUnit b at hF
  change spectralNorm D ≤ 8192 * (n : ℝ) ^ 3 * roundingUnit b * spectralNorm Y at hD
  have hU := qrHouseholderProducts_unitary b Y n
  have hZ := qrHouseholder_exactBasis_unitary b Y
  have hZU : U.conjTranspose * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hid : Y * X - 1 = U.conjTranspose * E + U.conjTranspose * F - U.conjTranspose * D * X := by
    have hf : U.conjTranspose * E + U.conjTranspose * F - U.conjTranspose * D * X =
        (U.conjTranspose * U) * (Y * X - 1) := by
      dsimp [E, F, D]
      noncomm_ring
    rw [hZU, one_mul] at hf
    exact hf.symm
  have ht1 := spectralNorm_sub_le (U.conjTranspose * E + U.conjTranspose * F)
    (U.conjTranspose * D * X)
  have ht2 := spectralNorm_add_le (U.conjTranspose * E) (U.conjTranspose * F)
  rw [spectralNorm_unitary_mul _ E hZ, spectralNorm_unitary_mul _ F hZ] at ht2
  have ht3 := spectralNorm_mul_le (U.conjTranspose * D) X
  rw [spectralNorm_unitary_mul _ D hZ] at ht3
  have hDw := mul_le_mul_of_nonneg_right hD hX0
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := pow_le_pow_right₀ hnreal (by decide : 2 ≤ 3)
  have hpw := mul_le_mul_of_nonneg_right hpow hu
  have hpos : 0 ≤ (n : ℝ) ^ 3 * roundingUnit b := by positivity
  have hc : 128 * (n : ℝ) ^ 2 * roundingUnit b + 8192 * (n : ℝ) ^ 3 * roundingUnit b ≤
      32768 * (n : ℝ) ^ 3 * roundingUnit b := by nlinarith
  have hw := mul_le_mul_of_nonneg_right hc
    (by positivity : 0 ≤ 1 + spectralNorm Y * spectralNorm X)
  change spectralNorm (Y * X - 1) ≤ _
  rw [hid]
  nlinarith [ht1, ht2, ht3, hsolveBound, hF, hDw, hw]

theorem inverseQR_error_and_norm (b : ℕ) (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (Y : Matrix (Fin n) (Fin n) ℂ) (hY : IsUnit Y)
    (hkernel : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b *
      (spectralNorm Y * spectralNorm Y⁻¹) ≤ 1 / 4) :
    spectralNorm (inverseQR b Y) ≤ 2 * spectralNorm Y⁻¹ ∧
      spectralNorm (inverseQR b Y - Y⁻¹) ≤
        3 * (32768 * (n : ℝ) ^ 3 * roundingUnit b) * spectralNorm Y * spectralNorm Y⁻¹ ^ 2 := by
  let X := inverseQR b Y
  let A := spectralNorm Y
  let B := spectralNorm Y⁻¹
  let a := 32768 * (n : ℝ) ^ 3 * roundingUnit b
  have hu := (roundingUnit_pos b).le
  have hA0 : 0 ≤ A := spectralNorm_nonneg Y
  have hB0 : 0 ≤ B := spectralNorm_nonneg Y⁻¹
  have hX0 := spectralNorm_nonneg X
  have ha0 : 0 ≤ a := by positivity
  have hκ := inverseCondition_ge_one hn Y hY
  have hκAB : 1 ≤ A * B := hκ
  obtain ⟨_, _, haκ, _, ha⟩ := inverseCondition_smallness b n hn _ hκ hkernel
  have haκ' : a * (A * B) ≤ 1 / 128 := haκ
  have ha' : a ≤ 1 / 128 := ha
  have hres := inverseQR_residual b hb hn Y hY hkernel
  change spectralNorm (Y * X - 1) ≤ a * (1 + A * spectralNorm X) at hres
  have hYiY : Y⁻¹ * Y = 1 := Y.nonsing_inv_mul (Y.isUnit_iff_isUnit_det.mp hY)
  have hid : Y⁻¹ * (Y * X - 1) = X - Y⁻¹ := by
    rw [mul_sub, ← mul_assoc, hYiY, one_mul, mul_one]
  have hem := spectralNorm_mul_le Y⁻¹ (Y * X - 1)
  rw [hid] at hem
  change spectralNorm (X - Y⁻¹) ≤ B * spectralNorm (Y * X - 1) at hem
  have he : spectralNorm (X - Y⁻¹) ≤ B * a * (1 + A * spectralNorm X) := by
    have hw := mul_le_mul_of_nonneg_left hres hB0
    nlinarith
  have ht := spectralNorm_add_le (X - Y⁻¹) Y⁻¹
  rw [sub_add_cancel] at ht
  change spectralNorm X ≤ spectralNorm (X - Y⁻¹) + B at ht
  have hself := mul_le_mul_of_nonneg_right haκ' hX0
  have hbase := mul_le_mul_of_nonneg_right ha' hB0
  have hX : spectralNorm X ≤ 2 * B := by nlinarith [he, ht, hself, hbase]
  have harg : 1 + A * spectralNorm X ≤ 3 * (A * B) := by
    have hw := mul_le_mul_of_nonneg_left hX hA0
    nlinarith
  have hfinal := he.trans (mul_le_mul_of_nonneg_left harg (mul_nonneg hB0 ha0))
  change spectralNorm X ≤ 2 * B ∧ spectralNorm (X - Y⁻¹) ≤ 3 * a * A * B ^ 2
  exact ⟨hX, by nlinarith [hfinal]⟩

theorem inverseQR_error (b : ℕ) (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (Y : Matrix (Fin n) (Fin n) ℂ) (hY : IsUnit Y)
    (hkernel : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b *
      (spectralNorm Y * spectralNorm Y⁻¹) ≤ 1 / 4) :
    spectralNorm (inverseQR b Y - Y⁻¹) ≤
      3 * (32768 * (n : ℝ) ^ 3 * roundingUnit b) * spectralNorm Y * spectralNorm Y⁻¹ ^ 2 :=
  (inverseQR_error_and_norm b hb hn Y hY hkernel).2

theorem inverseCoefficient_le_C0 (b n : ℕ) (hn : 1 ≤ n) :
    3 * (32768 * (n : ℝ) ^ 3 * roundingUnit b) ≤
      (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b := by
  have hu := (roundingUnit_pos b).le
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 6 :=
    pow_le_pow_right₀ hnreal (by decide : 3 ≤ 6)
  have hw := mul_le_mul_of_nonneg_right hpow hu
  have hn6 : 0 ≤ (n : ℝ) ^ 6 * roundingUnit b := by positivity
  norm_num only [pow_succ, pow_zero, one_mul]
  nlinarith

theorem inverseQR_kernel_C0 (b : ℕ) (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (Y : Matrix (Fin n) (Fin n) ℂ) (hY : IsUnit Y)
    (hkernel : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b *
      (spectralNorm Y * spectralNorm Y⁻¹) ≤ 1 / 4) :
    spectralNorm (inverseQR b Y - Y⁻¹) ≤
      (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b * spectralNorm Y * spectralNorm Y⁻¹ ^ 2 := by
  have he := inverseQR_error b hb hn Y hY hkernel
  exact he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (inverseCoefficient_le_C0 b n hn) (spectralNorm_nonneg Y))
    (sq_nonneg (spectralNorm Y⁻¹)))

end SchurFormal
