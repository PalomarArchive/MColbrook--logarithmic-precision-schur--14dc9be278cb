module
public import Schur.TriangularSolve
public section
namespace SchurFormal.InverseSolveVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def trailingIndex {n : ℕ} (i : Fin n) (j : Fin (n-(i.val+1))) : Fin n :=
  ⟨i.val+1+j.val,by have hi:=i.isLt;have hj:=j.isLt;omega⟩

theorem trailingIndex_zero {n : ℕ} (j : Fin n) : trailingIndex (0 : Fin (n+1)) j=j.succ := by
  apply Fin.ext
  simp [trailingIndex]
  omega

theorem trailingIndex_succ {n : ℕ} (i : Fin n) (j : Fin (n+1-(i.succ.val+1))) :
    trailingIndex i.succ j=(trailingIndex i ⟨j.val,by have hj:=j.isLt;simp only [Fin.val_succ] at hj;omega⟩).succ := by
  apply Fin.ext
  simp only [trailingIndex,Fin.val_succ]
  omega

theorem triangularSolve_row (b n : ℕ) (R : Matrix (Fin n) (Fin n) ℂ)
    (rhs : Fin n→ℂ) (i : Fin n) :
    triangularSolve b n R rhs i=inverseRowSolve b (R i i) (rhs i)
      (List.ofFn (fun j : Fin (n-(i.val+1)) =>
        (R i (trailingIndex i j),triangularSolve b n R rhs (trailingIndex i j)))) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun i => ?_) i
    · rw [triangularSolve_head]
      congr 1
      apply congrArg List.ofFn
      funext j
      rw [trailingIndex_zero,triangularSolve_tail]
    · rw [triangularSolve_tail,ih]
      congr 1
      apply List.ext_getElem
      · simp only [List.length_ofFn,Fin.val_succ]
        omega
      · intro j hj hj'
        simp only [List.getElem_ofFn]
        rw [trailingIndex_succ,triangularSolve_tail]

theorem inverseAccAux_append (b : ℕ) (z : ℂ) (xs ys : List (ℂ × ℂ)) :
    inverseAccAux b z (xs++ys)=inverseAccAux b (inverseAccAux b z ys) xs := by
  induction xs with
  | nil => rfl
  | cons p xs ih => simp only [List.cons_append,inverseAccAux,ih]

theorem inverseAccumulate_cons (b : ℕ) (z : ℂ) (p : ℂ × ℂ) (xs : List (ℂ × ℂ)) :
    inverseAccumulate b z (p::xs)=
      inverseAccumulate b (roundComplex b (z-roundComplexMul b p.1 p.2)) xs := by
  simp only [inverseAccumulate,List.reverse_cons,inverseAccAux_append,inverseAccAux]

end SchurFormal.InverseSolveVM
