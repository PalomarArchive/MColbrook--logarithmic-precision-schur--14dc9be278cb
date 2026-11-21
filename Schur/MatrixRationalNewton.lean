module

public import Schur.HFCNewtonPolynomials
public import Schur.MatrixLogDerivative
public import Schur.MatrixNewton
public import Mathlib.Tactic.NoncommRing

/-! Exact rational compatibility for every Newton iterate of a matrix whose
spectrum avoids the imaginary axis. Invertibility is derived from the roots
of the explicit numerator and denominator polynomials. -/

public section

open Polynomial

namespace SchurFormal.MatrixNewtonHFC

@[expose] def hasImaginaryResolvent {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ z : ℂ, z.re = 0 → IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - W)

@[expose] noncomputable def rationalNewton {n : ℕ} (m : ℕ)
    (W : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  aeval W (newtonNumerator m) * (aeval W (newtonDenominator m))⁻¹

theorem newton_polynomial_aeval_units {n : ℕ} (m : ℕ) (hm : 0 < m)
    (W : Matrix (Fin n) (Fin n) ℂ) (hW : hasImaginaryResolvent W) :
    IsUnit (aeval W (newtonNumerator m)) ∧ IsUnit (aeval W (newtonDenominator m)) := by
  constructor
  · apply matrix_aeval_isUnit_of_root_shifts W _ (IsAlgClosed.splits _) (newtonNumerator_ne_zero m hm)
    intro r hr
    have hre := newtonNumerator_root_re_zero m hm r
      ((Polynomial.mem_roots (newtonNumerator_ne_zero m hm)).mp hr)
    simpa only [neg_sub] using (hW r hre).neg
  · apply matrix_aeval_isUnit_of_root_shifts W _ (IsAlgClosed.splits _) (newtonDenominator_ne_zero m hm)
    intro r hr
    have hre := newtonDenominator_root_re_zero m hm r
      ((Polynomial.mem_roots (newtonDenominator_ne_zero m hm)).mp hr)
    simpa only [neg_sub] using (hW r hre).neg

theorem scalar_matrix_inv {n : ℕ} (c : ℂ) (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ = c⁻¹ • 1 := by
  apply Matrix.inv_eq_left_inv
  simp only [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul,
    mul_inv_cancel₀ hc, one_smul]

theorem rationalNewton_one {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) :
    rationalNewton 1 W = W := by
  simp only [rationalNewton, newtonNumerator_one, newtonDenominator_one,
    map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one]
  rw [scalar_matrix_inv 2 (by norm_num)]
  simp only [smul_mul_assoc, one_mul, mul_smul_comm, mul_one, smul_smul]
  norm_num

theorem matrix_commute_inv_right {n : ℕ} (P Q : Matrix (Fin n) (Fin n) ℂ)
    (hPQ : Commute P Q) (hQ : IsUnit Q) : P * Q⁻¹ = Q⁻¹ * P := by
  have hQiQ : Q⁻¹ * Q = 1 := Q.nonsing_inv_mul (Q.isUnit_iff_isUnit_det.mp hQ)
  have hQQi : Q * Q⁻¹ = 1 := Q.mul_nonsing_inv (Q.isUnit_iff_isUnit_det.mp hQ)
  calc
    _ = (Q⁻¹ * Q) * P * Q⁻¹ := by rw [hQiQ, one_mul]
    _ = Q⁻¹ * (Q * P) * Q⁻¹ := by noncomm_ring
    _ = Q⁻¹ * (P * Q) * Q⁻¹ := by rw [hPQ.eq]
    _ = (Q⁻¹ * P) * (Q * Q⁻¹) := by noncomm_ring
    _ = Q⁻¹ * P := by rw [hQQi, mul_one]

theorem rationalNewton_step {n : ℕ} (m : ℕ) (hm : 0 < m)
    (W : Matrix (Fin n) (Fin n) ℂ) (hW : hasImaginaryResolvent W) :
    MatrixNewton.matrixNewton (rationalNewton m W) = rationalNewton (2 * m) W := by
  let P := aeval W (newtonNumerator m)
  let Q := aeval W (newtonDenominator m)
  obtain ⟨hP, hQ⟩ := newton_polynomial_aeval_units m hm W hW
  have hPPi : P * P⁻¹ = 1 := P.mul_nonsing_inv (P.isUnit_iff_isUnit_det.mp hP)
  have hPiP : P⁻¹ * P = 1 := P.nonsing_inv_mul (P.isUnit_iff_isUnit_det.mp hP)
  have hQQi : Q * Q⁻¹ = 1 := Q.mul_nonsing_inv (Q.isUnit_iff_isUnit_det.mp hQ)
  have hPQ : Commute P Q := (Commute.all (newtonNumerator m) (newtonDenominator m)).map (aeval W)
  have hPQi := matrix_commute_inv_right P Q hPQ hQ
  have hInv : (P * Q⁻¹)⁻¹ = Q * P⁻¹ := by
    apply Matrix.inv_eq_left_inv
    calc
      _ = Q * (P⁻¹ * P) * Q⁻¹ := by noncomm_ring
      _ = 1 := by rw [hPiP, mul_one, hQQi]
  have hnum0 := congrArg (aeval W) (newtonNumerator_double m)
  simp only [map_mul, map_add, map_pow, aeval_C, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul] at hnum0
  have hnum : aeval W (newtonNumerator (2 * m)) = (1 / 2 : ℂ) • (P ^ 2 + Q ^ 2) := by
    have hs := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (1 / 2 : ℂ) • M) hnum0
    simpa only [smul_smul, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_smul] using hs
  have hden : aeval W (newtonDenominator (2 * m)) = P * Q := by
    rw [newtonDenominator_double, map_mul]
  change (1 / 2 : ℂ) • (P * Q⁻¹ + (P * Q⁻¹)⁻¹) =
    aeval W (newtonNumerator (2 * m)) * (aeval W (newtonDenominator (2 * m)))⁻¹
  rw [hInv, hnum, hden, Matrix.mul_inv_rev, smul_mul_assoc]
  congr 1
  symm
  calc
    _ = (P * (P * Q⁻¹)) * P⁻¹ + (Q * (Q * Q⁻¹)) * P⁻¹ := by noncomm_ring
    _ = (P * (Q⁻¹ * P)) * P⁻¹ + Q * P⁻¹ := by rw [hPQi, hQQi, mul_one]
    _ = (P * Q⁻¹) * (P * P⁻¹) + Q * P⁻¹ := by noncomm_ring
    _ = P * Q⁻¹ + Q * P⁻¹ := by rw [hPPi, mul_one]

theorem matrixNewton_iterate_rational {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ)
    (hW : hasImaginaryResolvent W) (r : ℕ) :
    (MatrixNewton.matrixNewton^[r]) W = rationalNewton (2 ^ r) W := by
  induction r with
  | zero => simpa only [pow_zero, Function.iterate_zero_apply] using (rationalNewton_one W).symm
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, rationalNewton_step (2 ^ r) (by positivity) W hW,
      pow_succ']

theorem matrixNewton_iterate_isUnit_of_imaginary_resolvent {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℂ) (hW : hasImaginaryResolvent W) (r : ℕ) :
    IsUnit ((MatrixNewton.matrixNewton^[r]) W) := by
  rw [matrixNewton_iterate_rational W hW r]
  obtain ⟨hP, hQ⟩ := newton_polynomial_aeval_units (2 ^ r) (by positivity) W hW
  unfold rationalNewton
  apply hP.mul
  simpa only [Matrix.nonsing_inv_eq_ringInverse] using hQ.ringInverse

end SchurFormal.MatrixNewtonHFC
