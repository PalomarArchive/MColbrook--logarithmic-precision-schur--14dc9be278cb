module

public import Schur.InverseKernelFinal
public import Schur.MatrixRounding
public import Schur.ExactRepresentation
public import Schur.MatrixNewton
public import Mathlib.Tactic

/-! The local error of an actual QR-inverse Newton step. Its halving is a
rounded primitive, proved exact on the already rounded addition result. -/

public section

namespace SchurFormal

set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def roundedNewtonStep (b : ℕ) {m : ℕ}
    (Y : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  roundMatrix b ((1 / 2 : ℂ) • roundedMatrixAdd b Y (inverseQR b Y))

theorem roundComplex_half_rounded_exact (b : ℕ) (hb : 2 ≤ b) (z : ℂ) :
    roundComplex b ((1 / 2 : ℂ) * roundComplex b z) = (1 / 2 : ℂ) * roundComplex b z := by
  apply Complex.ext
  · simpa [roundComplex, div_eq_mul_inv, mul_comm] using
      roundBits_exact_half b hb (roundBits b z.re) (roundBits_correct b hb z.re).1
  · simpa [roundComplex, div_eq_mul_inv, mul_comm] using
      roundBits_exact_half b hb (roundBits b z.im) (roundBits_correct b hb z.im).1

theorem roundedNewtonStep_eq_half (b : ℕ) (hb : 2 ≤ b) {m : ℕ}
    (Y : Matrix (Fin m) (Fin m) ℂ) :
    roundedNewtonStep b Y = (1 / 2 : ℂ) • roundedMatrixAdd b Y (inverseQR b Y) := by
  ext i j
  exact roundComplex_half_rounded_exact b hb ((Y + inverseQR b Y) i j)

theorem roundedNewtonStep_coefficient (m : ℕ) (hm : 1 ≤ m) (u R : ℝ)
    (hu : 0 ≤ u) (hR : 1 ≤ R) :
    (1 / 2 : ℝ) * (6 * (m : ℝ) ^ 2 * u * R +
      786432 * (m : ℝ) ^ 3 * u * R ^ 3) ≤
      (2 : ℝ) ^ 20 * (m : ℝ) ^ 6 * u * R ^ 3 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm2 : (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 6 :=
    pow_le_pow_right₀ hm1 (by decide : 2 ≤ 6)
  have hm3 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 6 :=
    pow_le_pow_right₀ hm1 (by decide : 3 ≤ 6)
  have hR3 : R ≤ R ^ 3 := by nlinarith [sq_nonneg (R - 1), mul_nonneg (by linarith : 0 ≤ R) (by nlinarith : 0 ≤ R ^ 2 - 1)]
  have hA : (m : ℝ) ^ 2 * u * R ≤ (m : ℝ) ^ 6 * u * R ^ 3 := by
    calc
      _ ≤ (m : ℝ) ^ 6 * u * R := by gcongr
      _ ≤ _ := by gcongr
  have hB : (m : ℝ) ^ 3 * u * R ^ 3 ≤ (m : ℝ) ^ 6 * u * R ^ 3 := by gcongr
  have hv : 0 ≤ (m : ℝ) ^ 6 * u * R ^ 3 := by positivity
  norm_num only [pow_succ, pow_zero, one_mul]
  nlinarith

theorem roundedNewtonStep_error (b : ℕ) (hb : 2 ≤ b) {m : ℕ} (hm : 1 ≤ m)
    (Y : Matrix (Fin m) (Fin m) ℂ) (hY : IsUnit Y) (R q : ℝ)
    (hR : 1 ≤ R)
    (hq : (2 : ℝ) ^ 20 * (m : ℝ) ^ 6 * roundingUnit b ≤ q)
    (hsmall : q * R ^ 2 ≤ 1 / 16)
    (hYn : spectralNorm Y ≤ 2 * R) (hYi : spectralNorm Y⁻¹ ≤ 2 * R) :
    spectralNorm (roundedNewtonStep b Y - MatrixNewton.matrixNewton Y) ≤ q * R ^ 3 := by
  have hu := (roundingUnit_pos b).le
  have hq0 : 0 ≤ q := (by positivity : 0 ≤ (2 : ℝ) ^ 20 * (m : ℝ) ^ 6 * roundingUnit b).trans hq
  have hR0 : 0 ≤ R := by linarith
  have hκ : spectralNorm Y * spectralNorm Y⁻¹ ≤ 4 * R ^ 2 := by
    have h := mul_le_mul hYn hYi (spectralNorm_nonneg Y⁻¹) (by positivity : 0 ≤ 2 * R)
    nlinarith
  have hkernel : (2 : ℝ) ^ 20 * (m : ℝ) ^ 6 * roundingUnit b *
      (spectralNorm Y * spectralNorm Y⁻¹) ≤ 1 / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hκ
      (by positivity : 0 ≤ (2 : ℝ) ^ 20 * (m : ℝ) ^ 6 * roundingUnit b)
    have h2 := mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ 4 * R ^ 2)
    nlinarith
  obtain ⟨hX, hE⟩ := inverseQR_error_and_norm b hb hm Y hY hkernel
  have hXn : spectralNorm (inverseQR b Y) ≤ 4 * R := by linarith
  have hAdd := roundedMatrixAdd_error b hb Y (inverseQR b Y)
  have hAdd' : spectralNorm (roundedMatrixAdd b Y (inverseQR b Y) - (Y + inverseQR b Y)) ≤
      6 * (m : ℝ) ^ 2 * roundingUnit b * R := by
    have hw := mul_le_mul_of_nonneg_left (add_le_add hYn hXn)
      (by positivity : 0 ≤ (m : ℝ) ^ 2 * roundingUnit b)
    nlinarith
  have hE' : spectralNorm (inverseQR b Y - Y⁻¹) ≤
      786432 * (m : ℝ) ^ 3 * roundingUnit b * R ^ 3 := by
    have hYi2 : spectralNorm Y⁻¹ ^ 2 ≤ (2 * R) ^ 2 :=
      pow_le_pow_left₀ (spectralNorm_nonneg _) hYi 2
    have hw := mul_le_mul hYn hYi2 (sq_nonneg _) (by positivity : 0 ≤ 2 * R)
    have hw2 := mul_le_mul_of_nonneg_left hw
      (by positivity : 0 ≤ 3 * (32768 * (m : ℝ) ^ 3 * roundingUnit b))
    nlinarith
  have hid : roundedNewtonStep b Y - MatrixNewton.matrixNewton Y =
      (1 / 2 : ℂ) • ((roundedMatrixAdd b Y (inverseQR b Y) - (Y + inverseQR b Y)) +
        (inverseQR b Y - Y⁻¹)) := by
    rw [roundedNewtonStep_eq_half b hb, MatrixNewton.matrixNewton, ← smul_sub]
    congr 1
    abel
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hid, spectralNorm_smul, hhalf]
  have ht := spectralNorm_add_le
    (roundedMatrixAdd b Y (inverseQR b Y) - (Y + inverseQR b Y)) (inverseQR b Y - Y⁻¹)
  have hc := roundedNewtonStep_coefficient m hm (roundingUnit b) R hu hR
  have hqR := mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ R ^ 3)
  nlinarith

end SchurFormal
