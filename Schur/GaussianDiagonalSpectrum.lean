module

public import Schur.GaussianSimpleSpectrum
public import Schur.MatrixNewton

/-! Simple labelled diagonalisation and the characteristic-polynomial event. -/

public section

open SchurFormal.MatrixNewton

namespace SchurFormal.Gaussian

theorem charpoly_similarDiagonal {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) :
    (similarDiagonal V lam).charpoly = (Matrix.diagonal lam).charpoly := by
  unfold similarDiagonal
  rw [Matrix.charpoly_mul_comm]
  simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

theorem similarDiagonal_charpoly_separable_iff {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) :
    (similarDiagonal V lam).charpoly.Separable ↔ Function.Injective lam := by
  rw [charpoly_similarDiagonal, Matrix.charpoly_diagonal]
  exact Polynomial.separable_prod_X_sub_C_iff

theorem similarDiagonal_charpoly_separable {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (hlam : Function.Injective lam) :
    (similarDiagonal V lam).charpoly.Separable :=
  (similarDiagonal_charpoly_separable_iff V lam).mpr hlam

#print axioms charpoly_similarDiagonal
#print axioms similarDiagonal_charpoly_separable_iff
#print axioms similarDiagonal_charpoly_separable

end SchurFormal.Gaussian
