module
public import Schur.ShiftedSign
public import Schur.LocalChildMatching
public import Schur.SpectralHalfLabels
public import Schur.CellAlternation
public section
open scoped Matrix Matrix.Norms.L2Operator
namespace SchurFormal.SubdivisionValue
open MatrixNewton EigenvectorConstruction LocalChildMatching CellSubdivision ShiftedSign
set_option backward.isDefEq.respectTransparency false

theorem equal_diagonalizations_eigenvalue {m : ℕ}
    (V W : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam mu : Fin m→ℂ)
    (h : similarDiagonal V lam=similarDiagonal W mu) (j : Fin m) :
    ∃ i,mu j=lam i := by
  have hz := similarDiagonal_eigenvalue_mem_spectrum W mu j
  rw [← h] at hz
  have hp := (Matrix.mem_spectrum_iff_isRoot_charpoly (A:=similarDiagonal V lam)).mp hz
  change (similarDiagonal V lam).charpoly.eval (mu j)=0 at hp
  rw [Gaussian.charpoly_similarDiagonal,Matrix.charpoly_diagonal] at hp
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at hp
  obtain ⟨i,hi,hzero⟩ := Finset.prod_eq_zero_iff.mp hp
  exact ⟨i,sub_eq_zero.mp hzero⟩

theorem orientationScalar_norm (horizontal : Bool) : ‖orientationScalar horizontal‖=1 := by
  cases horizontal <;> simp [orientationScalar]

theorem separated_half_initial (horizontal lower : Bool) (x y : ℂ) (cut eta : ℝ)
    (heta : 0 < eta) (hclose : ‖x-y‖ ≤ eta/4)
    (hsep : eta/2 ≤ |(orientationScalar horizontal*x).re-cut|)
    (hside : if lower then (orientationScalar horizontal*x).re < cut
      else cut < (orientationScalar horizontal*x).re) :
    if lower then (orientationScalar horizontal*y).re < cut
      else cut < (orientationScalar horizontal*y).re := by
  have habs : |(orientationScalar horizontal*x).re-(orientationScalar horizontal*y).re| ≤ eta/4 := by
    have hh := Complex.abs_re_le_norm (orientationScalar horizontal*(x-y))
    rw [norm_mul,orientationScalar_norm,one_mul] at hh
    have he : (orientationScalar horizontal*(x-y)).re=
        (orientationScalar horizontal*x).re-(orientationScalar horizontal*y).re := by
      rw [mul_sub,Complex.sub_re]
    rw [he] at hh
    exact hh.trans hclose
  have hboth := abs_le.mp habs
  cases lower with
  | false =>
    simp only [Bool.false_eq_true,ite_false] at hside ⊢
    rw [abs_of_pos (sub_pos.mpr hside)] at hsep
    linarith
  | true =>
    simp only [ite_true] at hside ⊢
    rw [abs_of_neg (sub_neg.mpr hside)] at hsep
    linarith

theorem global_child_initial_half {n m r : ℕ}
    (lam0 : Fin n→ℂ) (old : Fin m→ℂ) (oldLabels : Fin m→Fin n)
    (exactChild localChild globalChild : Fin r→ℂ)
    (newLabels : Fin r→Fin n)
    (W U : (Matrix (Fin r) (Fin r) ℂ)ˣ)
    (hMatrix : similarDiagonal W localChild=similarDiagonal U globalChild)
    (horizontal lower : Bool) (cut eta g : ℝ)
    (heta : 0 < eta) (hg : 0 < g) (hetag : eta ≤ g)
    (hgap : ∀ i j,i≠j → g ≤ ‖lam0 i-lam0 j‖)
    (hold : ∀ i,‖old i-lam0 (oldLabels i)‖ ≤ eta/4)
    (hlocal : ∀ j,‖localChild j-exactChild j‖ ≤ eta/16)
    (hglobal : ∀ j,‖globalChild j-lam0 (newLabels j)‖ ≤ eta/4)
    (hsep : ∀ i,eta/2 ≤ |(orientationScalar horizontal*old i).re-cut|)
    (hexact : ∀ j,∃ i,exactChild j=old i ∧
      if lower then (orientationScalar horizontal*old i).re < cut
        else cut < (orientationScalar horizontal*old i).re) :
    ∀ j,∃ i,newLabels j=oldLabels i ∧
      if lower then (orientationScalar horizontal*lam0 (newLabels j)).re < cut
        else cut < (orientationScalar horizontal*lam0 (newLabels j)).re := by
  intro j
  obtain ⟨l,heq⟩ := equal_diagonalizations_eigenvalue W U localChild globalChild hMatrix j
  obtain ⟨i,hi,hside⟩ := hexact l
  have hlocalOld : ‖globalChild j-old i‖ ≤ eta/16 := by
    rw [heq,← hi]
    exact hlocal l
  have hlocalInitial := local_initial_label_distance (globalChild j) (old i)
    (lam0 (oldLabels i)) eta hlocalOld (hold i)
  have hagree := local_global_label_agree lam0 g eta hg heta.le hetag hgap
    (globalChild j) (oldLabels i) (newLabels j) hlocalInitial (hglobal j)
  refine ⟨i,hagree.symm,?_⟩
  rw [← hagree]
  exact separated_half_initial horizontal lower (old i) (lam0 (oldLabels i)) cut eta
    heta (hold i) (hsep i) hside

theorem global_child_cell_membership {n m r : ℕ}
    (cell : Cell) (lam0 : Fin n→ℂ) (oldLabels : Fin m→Fin n)
    (newLabels : Fin r→Fin n) (horizontal lower : Bool)
    (hold : ∀ i,cell.contains (lam0 (oldLabels i)))
    (hnew : ∀ j,∃ i,newLabels j=oldLabels i ∧
      if lower then (orientationScalar horizontal*lam0 (newLabels j)).re < cell.midpoint horizontal
        else cell.midpoint horizontal < (orientationScalar horizontal*lam0 (newLabels j)).re) :
    ∀ j,(cell.bisect horizontal lower).contains (lam0 (newLabels j)) := by
  intro j
  obtain ⟨i,hi,hside⟩ := hnew j
  apply bisect_contains cell horizontal lower _ (by rw [hi]; exact hold i)
  have hcoord (z : ℂ) : (orientationScalar horizontal*z).re=
      if horizontal then z.im else z.re := by
    cases horizontal <;> simp [orientationScalar,Complex.mul_re]
  rw [hcoord] at hside
  cases lower <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hside ⊢ <;>
    exact hside.le
end SchurFormal.SubdivisionValue
