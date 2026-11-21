module

public import Schur.MatrixCompression
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! Diagonal-block compression is an algebra homomorphism on the actual
upper-block-triangular subalgebra. Thus it preserves every polynomial. -/

public section

open Polynomial

namespace SchurFormal.BlockCompression

set_option backward.isDefEq.respectTransparency false

theorem toSquareBlock_mul {n : ℕ} (b : Fin n → ℕ) (a : ℕ)
    (M N : Matrix (Fin n) (Fin n) ℂ) (hM : M.BlockTriangular b) (hN : N.BlockTriangular b) :
    (M * N).toSquareBlock b a = M.toSquareBlock b a * N.toSquareBlock b a := by
  classical
  ext i j
  change (∑ k : Fin n, M i.val k * N k j.val) =
    ∑ k : {k : Fin n // b k = a}, M i.val k.val * N k.val j.val
  have hz : (∑ k : {k : Fin n // b k ≠ a}, M i.val k.val * N k.val j.val) = 0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rcases lt_or_gt_of_ne k.property with hka | hak
    · have hzero : M i.val k.val = 0 := hM (by rw [i.property]; exact hka)
      rw [hzero, zero_mul]
    · have hzero : N k.val j.val = 0 := hN (by rw [j.property]; exact hak)
      rw [hzero, mul_zero]
  have hs := Fintype.sum_subtype_add_sum_subtype (fun k : Fin n => b k = a)
    (fun k => M i.val k * N k j.val)
  rw [hz, add_zero] at hs
  exact hs.symm

@[expose] noncomputable def blockCompressionAlgHom {n : ℕ} (b : Fin n → ℕ) (a : ℕ) :
    Matrix.blockTriangularSubalgebra ℂ ℂ b →ₐ[ℂ]
      Matrix {i : Fin n // b i = a} {i : Fin n // b i = a} ℂ where
  toFun M := M.val.toSquareBlock b a
  map_zero' := rfl
  map_add' := by intro M N; rfl
  map_one' := by
    change (1 : Matrix (Fin n) (Fin n) ℂ).submatrix Subtype.val Subtype.val = 1
    exact Matrix.submatrix_one _ Subtype.val_injective
  map_mul' := by
    intro M N
    exact toSquareBlock_mul b a M.val N.val M.property N.property
  commutes' := by
    intro r
    change (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) r).submatrix Subtype.val Subtype.val =
      algebraMap ℂ (Matrix {i : Fin n // b i = a} {i : Fin n // b i = a} ℂ) r
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    change r • ((1 : Matrix (Fin n) (Fin n) ℂ).submatrix Subtype.val Subtype.val) =
      r • (1 : Matrix {i : Fin n // b i = a} {i : Fin n // b i = a} ℂ)
    rw [Matrix.submatrix_one _ Subtype.val_injective]

theorem blockTriangular_aeval {n : ℕ} (b : Fin n → ℕ)
    (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.BlockTriangular b) (p : ℂ[X]) :
    (aeval S p).BlockTriangular b := by
  let B := Matrix.blockTriangularSubalgebra ℂ ℂ b
  let x : B := ⟨S, hS⟩
  let incl : B →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ := B.val
  have hfull : aeval S p = incl (aeval x p) := Polynomial.aeval_algHom_apply incl x p
  rw [hfull]
  exact (aeval x p).property

theorem toSquareBlock_aeval {n : ℕ} (b : Fin n → ℕ) (a : ℕ)
    (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.BlockTriangular b) (p : ℂ[X]) :
    (aeval S p).toSquareBlock b a = aeval (S.toSquareBlock b a) p := by
  let B := Matrix.blockTriangularSubalgebra ℂ ℂ b
  let x : B := ⟨S, hS⟩
  let incl : B →ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ := B.val
  have hfull : aeval S p = incl (aeval x p) := Polynomial.aeval_algHom_apply incl x p
  have hblock := Polynomial.aeval_algHom_apply (blockCompressionAlgHom b a) x p
  rw [hfull]
  exact hblock.symm

theorem diagonal_block_charpoly_dvd {n : ℕ} (b : Fin n → ℕ) (a : ℕ)
    (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.BlockTriangular b)
    (ha : a ∈ (Finset.univ : Finset (Fin n)).image b) :
    (S.toSquareBlock b a).charpoly ∣ S.charpoly := by
  classical
  rw [hS.charpoly]
  exact Finset.dvd_prod_of_mem (fun c => (S.toSquareBlock b c).charpoly) ha

theorem diagonal_block_charpoly_separable {n : ℕ} (b : Fin n → ℕ) (a : ℕ)
    (S : Matrix (Fin n) (Fin n) ℂ) (hS : S.BlockTriangular b)
    (ha : a ∈ (Finset.univ : Finset (Fin n)).image b) (hsep : S.charpoly.Separable) :
    (S.toSquareBlock b a).charpoly.Separable := by
  exact hsep.of_dvd (diagonal_block_charpoly_dvd b a S hS ha)

end SchurFormal.BlockCompression
