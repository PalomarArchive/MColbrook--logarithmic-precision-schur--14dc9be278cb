module

public import Schur.BlockCompression
public import Schur.EigenbasisNormalization
public import Mathlib.LinearAlgebra.Lagrange

/-! Exact Lagrange polynomials identify the full and compressed rank-one
spectral projectors. All evaluations use the actual diagonalising matrix. -/

public section

open Polynomial

namespace SchurFormal.ProjectorConditioning

set_option backward.isDefEq.respectTransparency false

open MatrixNewton

theorem similarDiagonal_pow {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (k : ℕ) :
    (similarDiagonal V lam)^k = similarDiagonal V (fun i => (lam i)^k) := by
  induction k with
  | zero => simpa using (similarDiagonal_one V).symm
  | succ k ih =>
    rw [pow_succ, ih, similarDiagonal_mul]
    congr 1

theorem aeval_similarDiagonal {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (p : ℂ[X]) :
    aeval (similarDiagonal V lam) p = similarDiagonal V (fun i => p.eval (lam i)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq, ← similarDiagonal_add]
    congr 1
    funext i
    simp only [Polynomial.eval_add]
  | monomial k c =>
    simp only [Polynomial.aeval_monomial, Polynomial.eval_monomial]
    rw [similarDiagonal_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
    exact (similarDiagonal_smul V c (fun i => (lam i)^k)).symm

theorem lagrange_eval_selector {n : ℕ} (lam : Fin n → ℂ) (hlam : Function.Injective lam)
    (i k : Fin n) :
    (Lagrange.basis Finset.univ lam i).eval (lam k) = if k = i then 1 else 0 := by
  classical
  by_cases h : k = i
  · subst k
    simp only [ite_true]
    apply Lagrange.eval_basis_self _ (Finset.mem_univ i)
    intro x hx y hy hxy
    exact hlam hxy
  · rw [ite_eq_right (fun ht => False.elim (h ht))]
    exact Lagrange.eval_basis_of_ne (Ne.symm h) (Finset.mem_univ k)

theorem aeval_lagrange_basisProjector {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ)
    (hlam : Function.Injective lam) (i : Fin n) :
    aeval (similarDiagonal V lam) (Lagrange.basis Finset.univ lam i) = basisProjector V i := by
  classical
  rw [aeval_similarDiagonal]
  unfold basisProjector
  congr 1
  funext k
  rw [lagrange_eval_selector lam hlam i k]
  simp [Pi.single_apply, eq_comm]

end SchurFormal.ProjectorConditioning
