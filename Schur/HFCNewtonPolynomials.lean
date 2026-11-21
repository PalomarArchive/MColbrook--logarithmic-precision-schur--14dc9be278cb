module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity

/-! Polynomial data for the exact partial-fraction proof of the uniform
Newton bound. No contour formula or diagonalisation of a nearby matrix is
assumed. The rational function is the quotient of these two polynomials. -/

public section

open Polynomial

namespace SchurFormal.MatrixNewtonHFC

@[expose] noncomputable def newtonNumerator (m : ℕ) : ℂ[X] := (X + 1) ^ m + (X - 1) ^ m

@[expose] noncomputable def newtonDenominator (m : ℕ) : ℂ[X] := (X + 1) ^ m - (X - 1) ^ m

theorem eval_newtonNumerator (m : ℕ) (z : ℂ) :
    (newtonNumerator m).eval z = (z + 1) ^ m + (z - 1) ^ m := by
  simp [newtonNumerator]

theorem eval_newtonDenominator (m : ℕ) (z : ℂ) :
    (newtonDenominator m).eval z = (z + 1) ^ m - (z - 1) ^ m := by
  simp [newtonDenominator]

theorem re_zero_of_norm_add_one_eq (z : ℂ) (hz : ‖z + 1‖ = ‖z - 1‖) : z.re = 0 := by
  have hsq := congrArg (fun x : ℝ => x ^ 2) hz
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.one_re,
    Complex.sub_re, Complex.add_im, Complex.one_im, Complex.sub_im, add_zero,
    sub_zero] at hsq
  nlinarith

theorem newtonNumerator_root_re_zero (m : ℕ) (hm : 0 < m) (z : ℂ)
    (hz : (newtonNumerator m).eval z = 0) : z.re = 0 := by
  rw [eval_newtonNumerator] at hz
  have he : (z + 1) ^ m = -((z - 1) ^ m) := eq_neg_of_add_eq_zero_left hz
  have hn := congrArg norm he
  simp only [norm_pow, norm_neg] at hn
  exact re_zero_of_norm_add_one_eq z
    ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (ne_of_gt hm)).mp hn)

theorem newtonDenominator_root_re_zero (m : ℕ) (hm : 0 < m) (z : ℂ)
    (hz : (newtonDenominator m).eval z = 0) : z.re = 0 := by
  rw [eval_newtonDenominator, sub_eq_zero] at hz
  have hn := congrArg norm hz
  simp only [norm_pow] at hn
  exact re_zero_of_norm_add_one_eq z
    ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (ne_of_gt hm)).mp hn)

theorem newtonNumerator_ne_zero (m : ℕ) (hm : 0 < m) : newtonNumerator m ≠ 0 := by
  intro hz
  have he := congrArg (Polynomial.eval (1 : ℂ)) hz
  simp [newtonNumerator, ne_of_gt hm] at he

theorem newtonDenominator_ne_zero (m : ℕ) (hm : 0 < m) : newtonDenominator m ≠ 0 := by
  intro hz
  have he := congrArg (Polynomial.eval (1 : ℂ)) hz
  simp [newtonDenominator, ne_of_gt hm] at he

theorem newtonDenominator_natDegree_le (m : ℕ) :
    (newtonDenominator m).natDegree ≤ m := by
  unfold newtonDenominator
  refine (Polynomial.natDegree_sub_le _ _).trans ?_
  simp only [Polynomial.natDegree_pow]
  have hp : (X + (1 : ℂ[X])).natDegree ≤ 1 := by
    simpa only [Polynomial.natDegree_X, Polynomial.natDegree_one, max_eq_left
      (show (0 : ℕ) ≤ 1 by omega)] using Polynomial.natDegree_add_le (X : ℂ[X]) 1
  have hm : (X - (1 : ℂ[X])).natDegree ≤ 1 := by
    simpa only [Polynomial.natDegree_X, Polynomial.natDegree_one, max_eq_left
      (show (0 : ℕ) ≤ 1 by omega)] using Polynomial.natDegree_sub_le (X : ℂ[X]) 1
  exact max_le (by simpa using Nat.mul_le_mul_left m hp)
    (by simpa using Nat.mul_le_mul_left m hm)

theorem newtonDenominator_roots_card_le (m : ℕ) :
    (newtonDenominator m).roots.card ≤ m :=
  (Polynomial.card_roots' _).trans (newtonDenominator_natDegree_le m)

/-- The logarithmic derivative produces the desired partial-fraction weights. -/
theorem newtonPolynomial_derivative_identity (m : ℕ) (hm : 0 < m) :
    C (m : ℂ) * newtonNumerator m =
      C (m : ℂ) * X * newtonDenominator m +
        (1 - X ^ 2) * (newtonDenominator m).derivative := by
  cases m with
  | zero => omega
  | succ k =>
    simp only [newtonNumerator, newtonDenominator, Polynomial.derivative_sub,
      Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_X,
      Polynomial.derivative_one, add_zero, sub_zero, mul_one, Nat.add_sub_cancel]
    simp only [pow_succ]
    ring

theorem newtonNumerator_one : newtonNumerator 1 = C (2 : ℂ) * X := by
  simp only [newtonNumerator, pow_one, map_ofNat]
  ring

theorem newtonDenominator_one : newtonDenominator 1 = C (2 : ℂ) := by
  simp only [newtonDenominator, pow_one, map_ofNat]
  ring

theorem newtonNumerator_double (m : ℕ) :
    C (2 : ℂ) * newtonNumerator (2 * m) =
      (newtonNumerator m) ^ 2 + (newtonDenominator m) ^ 2 := by
  simp only [newtonNumerator, newtonDenominator, two_mul, pow_add, map_ofNat]
  ring

theorem newtonDenominator_double (m : ℕ) :
    newtonDenominator (2 * m) = newtonNumerator m * newtonDenominator m := by
  simp only [newtonNumerator, newtonDenominator, two_mul, pow_add]
  ring

end SchurFormal.MatrixNewtonHFC
