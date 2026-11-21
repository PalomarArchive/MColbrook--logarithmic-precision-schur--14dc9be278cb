module

public import Schur.GaussianDiagonalSpectrum
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A separable characteristic polynomial gives an actual simple eigenbasis.
The root/eigenvalue and eigenvector-independence theorems are reused from Mathlib. -/

public section

open SchurFormal.MatrixNewton
open scoped Matrix

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

theorem simple_polynomial_root_labels (p : Polynomial ℂ) (hsep : p.Separable)
    (n : ℕ) (hdegree : p.natDegree = n) :
    ∃ lam : Fin n → ℂ, Function.Injective lam ∧ ∀ i, p.IsRoot (lam i) := by
  classical
  have hcard : Fintype.card {z : ℂ // z ∈ p.roots.toFinset} = n := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots hsep),
      ← (IsAlgClosed.splits p).natDegree_eq_card_roots, hdegree]
  let e : {z : ℂ // z ∈ p.roots.toFinset} ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let lam : Fin n → ℂ := fun i => (e.symm i).val
  refine ⟨lam, ?_, ?_⟩
  · intro i j hij
    apply e.symm.injective
    exact Subtype.ext hij
  · intro i
    apply Polynomial.isRoot_of_mem_roots
    exact Multiset.mem_toFinset.mp (e.symm i).property

theorem exists_simple_diagonalization_of_charpoly_separable {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (hsep : M.charpoly.Separable) :
    ∃ (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ),
      Function.Injective lam ∧ M = similarDiagonal V lam := by
  classical
  obtain ⟨lam, hinj, hroot⟩ := simple_polynomial_root_labels M.charpoly hsep n
    (by simp only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
  have hvalue (i : Fin n) : Module.End.HasEigenvalue (Matrix.toLin' M) (lam i) := by
    apply (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    rw [Matrix.charpoly_toLin']
    exact hroot i
  choose v hv using fun i => (hvalue i).exists_hasEigenvector
  have hli : LinearIndependent ℂ v :=
    Module.End.eigenvectors_linearIndependent' (Matrix.toLin' M) lam hinj v hv
  let B : Matrix (Fin n) (Fin n) ℂ := fun k i => v i k
  have hcol : B.col = v := by
    funext i k
    rfl
  have hliB : LinearIndependent ℂ B.col := by
    rw [hcol]
    exact hli
  have hunit : IsUnit B := Matrix.linearIndependent_cols_iff_isUnit.mp hliB
  have hMB : M * B = B * Matrix.diagonal lam := by
    ext k i
    have heigen : M *ᵥ v i = lam i • v i := by
      have h := (Module.End.mem_eigenspace_iff).mp (hv i).1
      simpa only [Matrix.toLin'_apply] using h
    have hcoord := congrFun heigen k
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, B, Matrix.diagonal,
      mul_comm] using hcoord
  obtain ⟨V, hV⟩ := hunit
  refine ⟨V, lam, hinj, ?_⟩
  have hMV : M * (V : Matrix (Fin n) (Fin n) ℂ) =
      (V : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal lam := by
    simpa only [hV] using hMB
  unfold similarDiagonal
  calc
    M = (M * (V : Matrix (Fin n) (Fin n) ℂ)) *
        ((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) := by
      simp [Matrix.mul_assoc]
    _ = _ := by rw [hMV]

#print axioms simple_polynomial_root_labels
#print axioms exists_simple_diagonalization_of_charpoly_separable

end SchurFormal.Gaussian
