module

public import Schur.BlockCompression
public import Schur.BlockAssembly
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-! Actual diagonal blocks represented on Fin m preserve polynomial
evaluation and have contractive norm and dividing characteristic polynomial. -/

public section

open Polynomial

namespace SchurFormal.BlockCompression

set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def reindexedBlock {n m : ℕ} (b : Fin n → ℕ) (a : ℕ)
    (e : {i : Fin n // b i = a} ≃ Fin m) (S : Matrix (Fin n) (Fin n) ℂ) :=
  Matrix.reindex e e (S.toSquareBlock b a)

@[expose] def blockIndexEmbedding {n m : ℕ} {b : Fin n → ℕ} {a : ℕ}
    (e : {i : Fin n // b i = a} ≃ Fin m) : Fin m ↪ Fin n where
  toFun j := (e.symm j).val
  inj' := by intro i j h; exact e.symm.injective (Subtype.ext h)

theorem reindexedBlock_norm_le {n m : ℕ} (b : Fin n → ℕ) (a : ℕ)
    (e : {i : Fin n // b i = a} ≃ Fin m) (S : Matrix (Fin n) (Fin n) ℂ) :
    spectralNorm (reindexedBlock b a e S) ≤ spectralNorm S := by
  change spectralNorm (S.submatrix (blockIndexEmbedding e) (blockIndexEmbedding e)) ≤ spectralNorm S
  exact MatrixCompression.principal_submatrix_spectralNorm_le _ _

theorem reindexedBlock_aeval {n m : ℕ} (b : Fin n → ℕ) (a : ℕ)
    (e : {i : Fin n // b i = a} ≃ Fin m)
    (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.BlockTriangular b) (p : ℂ[X]) :
    reindexedBlock b a e (aeval S p) = aeval (reindexedBlock b a e S) p := by
  unfold reindexedBlock
  rw [toSquareBlock_aeval b a S hS p]
  exact (Polynomial.aeval_algHom_apply (Matrix.reindexAlgEquiv ℂ ℂ e)
    (S.toSquareBlock b a) p).symm

theorem reindexedBlock_charpoly_dvd {n m : ℕ} (b : Fin n → ℕ) (a : ℕ)
    (e : {i : Fin n // b i = a} ≃ Fin m) (hm : 0 < m)
    (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.BlockTriangular b) :
    (reindexedBlock b a e S).charpoly ∣ S.charpoly := by
  have ha : a ∈ (Finset.univ : Finset (Fin n)).image b :=
    Finset.mem_image.mpr ⟨(e.symm ⟨0, hm⟩).val, Finset.mem_univ _, (e.symm ⟨0, hm⟩).property⟩
  unfold reindexedBlock
  rw [Matrix.charpoly_reindex]
  exact diagonal_block_charpoly_dvd b a S hS ha

theorem reindexedBlock_charpoly_separable {n m : ℕ} (b : Fin n → ℕ) (a : ℕ)
    (e : {i : Fin n // b i = a} ≃ Fin m) (hm : 0 < m)
    (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.BlockTriangular b) (hsep : S.charpoly.Separable) :
    (reindexedBlock b a e S).charpoly.Separable :=
  hsep.of_dvd (reindexedBlock_charpoly_dvd b a e hm S hS)

theorem reindexedBlock_spectrum_subset {n m : ℕ} (b : Fin n → ℕ) (a : ℕ)
    (e : {i : Fin n // b i = a} ≃ Fin m) (hm : 0 < m)
    (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.BlockTriangular b) :
    spectrum ℂ (reindexedBlock b a e S) ⊆ spectrum ℂ S := by
  intro z hz
  have hr := (Matrix.mem_spectrum_iff_isRoot_charpoly (A := reindexedBlock b a e S)).mp hz
  obtain ⟨q, hq⟩ := reindexedBlock_charpoly_dvd b a e hm S hS
  apply Matrix.mem_spectrum_of_isRoot_charpoly
  change S.charpoly.eval z = 0
  rw [hq, Polynomial.eval_mul, hr.eq_zero, zero_mul]

end SchurFormal.BlockCompression
