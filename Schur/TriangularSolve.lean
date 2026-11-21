module

public import Schur.InverseKernelRows
public import Mathlib.Tactic

/-! Finite triangular substitution. The trailing solution is computed once
and reused in the leading row. Every scalar update is the rounded row kernel. -/

public section

namespace SchurFormal

open scoped Matrix

@[expose] noncomputable def triangularSolve (b : ℕ) : (n : ℕ) →
    Matrix (Fin n) (Fin n) ℂ → (Fin n → ℂ) → (Fin n → ℂ)
  | 0, _, _ => Fin.elim0
  | n + 1, R, rhs =>
    let tail := triangularSolve b n (fun i j => R i.succ j.succ) (fun i => rhs i.succ)
    Fin.cons (inverseRowSolve b (R 0 0) (rhs 0)
      (List.ofFn (fun j : Fin n => (R 0 j.succ, tail j)))) tail

theorem triangularSolve_head (b n : ℕ) (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (rhs : Fin (n + 1) → ℂ) :
    triangularSolve b (n + 1) R rhs 0 = inverseRowSolve b (R 0 0) (rhs 0)
      (List.ofFn (fun j : Fin n => (R 0 j.succ,
        triangularSolve b n (fun i j => R i.succ j.succ) (fun i => rhs i.succ) j))) := rfl

theorem triangularSolve_tail (b n : ℕ) (R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (rhs : Fin (n + 1) → ℂ) (i : Fin n) :
    triangularSolve b (n + 1) R rhs i.succ =
      triangularSolve b n (fun i j => R i.succ j.succ) (fun i => rhs i.succ) i := rfl

theorem triangularSolve_residual (b : ℕ) (hb : 2 ≤ b) (m : ℕ) (hm : 1 ≤ m)
    (hsmall : (m : ℝ) * roundingUnit b ≤ 1 / 1024) :
    ∀ n : ℕ, n ≤ m → ∀ (R : Matrix (Fin n) (Fin n) ℂ) (rhs : Fin n → ℂ),
      (∀ i j : Fin n, j < i → R i j = 0) → (∀ i : Fin n, R i i ≠ 0) →
      ∀ i : Fin n,
        ‖(R *ᵥ triangularSolve b n R rhs) i - rhs i‖ ≤
          64 * (m : ℝ) * roundingUnit b *
            (‖rhs i‖ + ∑ j, ‖R i j‖ * ‖triangularSolve b n R rhs j‖) := by
  have hu : 0 ≤ roundingUnit b := (roundingUnit_pos b).le
  intro n
  induction n with
  | zero => intro hn R rhs htri hdiag i; exact Fin.elim0 i
  | succ n ih =>
    intro hn R rhs htri hdiag i
    let T : Matrix (Fin n) (Fin n) ℂ := fun a j => R a.succ j.succ
    let v : Fin n → ℂ := fun j => rhs j.succ
    let tail := triangularSolve b n T v
    have hTtri : ∀ i j : Fin n, j < i → T i j = 0 := by
      intro i j hij
      exact htri i.succ j.succ (by simpa using hij)
    have hTdiag : ∀ i : Fin n, T i i ≠ 0 := fun i => hdiag i.succ
    have ht := ih (by omega) T v hTtri hTdiag
    refine Fin.cases ?_ (fun j => ?_) i
    · let xs := List.ofFn (fun j : Fin n => (R 0 j.succ, tail j))
      have he := inverseRowSolve_residual b hb m hm (R 0 0) (rhs 0) (hdiag 0) xs
        (by simp [xs]; omega) hsmall
      have hres : (R *ᵥ triangularSolve b (n + 1) R rhs) 0 - rhs 0 =
          R 0 0 * inverseRowSolve b (R 0 0) (rhs 0) xs + exactDot xs - rhs 0 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, triangularSolve_head,
          triangularSolve_tail, xs, tail, T, v, exactDot_ofFn]
      have hweights : (∑ j : Fin (n + 1), ‖R 0 j‖ * ‖triangularSolve b (n + 1) R rhs j‖) =
          ‖R 0 0‖ * ‖triangularSolve b (n + 1) R rhs 0‖ + dotWeight xs := by
        simp [Fin.sum_univ_succ, triangularSolve_tail, xs, dotWeight_ofFn, tail, T, v]
      have hw : ‖rhs 0‖ + dotWeight xs ≤ ‖rhs 0‖ +
          ∑ j : Fin (n + 1), ‖R 0 j‖ * ‖triangularSolve b (n + 1) R rhs j‖ := by
        rw [hweights]
        nlinarith [mul_nonneg (norm_nonneg (R 0 0))
          (norm_nonneg (triangularSolve b (n + 1) R rhs 0))]
      rw [hres]
      exact he.trans (mul_le_mul_of_nonneg_left hw (by positivity))
    · have hzero : R j.succ 0 = 0 := htri j.succ 0 (by simp)
      have hres : (R *ᵥ triangularSolve b (n + 1) R rhs) j.succ - rhs j.succ =
          (T *ᵥ tail) j - v j := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, triangularSolve_tail, hzero, T, v, tail]
      have hweights : (‖rhs j.succ‖ + ∑ a : Fin (n + 1),
          ‖R j.succ a‖ * ‖triangularSolve b (n + 1) R rhs a‖) =
          ‖v j‖ + ∑ a : Fin n, ‖T j a‖ * ‖tail a‖ := by
        simp [Fin.sum_univ_succ, triangularSolve_tail, hzero, T, v, tail]
      rw [hres, hweights]
      exact ht j

@[expose] noncomputable def inverseTriangularMatrix (b n : ℕ)
    (R V : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => triangularSolve b n R (fun k => V k j) i

theorem inverseTriangularMatrix_entry_residual (b : ℕ) (hb : 2 ≤ b) (n : ℕ) (hn : 1 ≤ n)
    (R V : Matrix (Fin n) (Fin n) ℂ)
    (htri : ∀ i j : Fin n, j < i → R i j = 0) (hdiag : ∀ i : Fin n, R i i ≠ 0)
    (hsmall : (n : ℝ) * roundingUnit b ≤ 1 / 1024) (i j : Fin n) :
    ‖(R * inverseTriangularMatrix b n R V - V) i j‖ ≤
      64 * (n : ℝ) * roundingUnit b *
        (‖V i j‖ + ∑ k, ‖R i k‖ * ‖inverseTriangularMatrix b n R V k j‖) := by
  have he := triangularSolve_residual b hb n hn hsmall n le_rfl R (fun k => V k j)
    htri hdiag i
  simpa [inverseTriangularMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct] using he

end SchurFormal
