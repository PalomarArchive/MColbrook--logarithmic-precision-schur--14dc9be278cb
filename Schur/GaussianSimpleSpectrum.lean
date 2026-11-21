module

public import Schur.GaussianAffinePolynomial
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Univ
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.Separable

/-! Simple characteristic spectrum has probability one under actual independent
nondegenerate complex Gaussian perturbations. The universal characteristic
polynomial and resultant mapping theorems are reused from Mathlib. -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def characteristicResultant (n : ℕ) :
    MvPolynomial (Fin n × Fin n) ℂ :=
  Polynomial.resultant (Matrix.charpoly.univ ℂ (Fin n))
    (Matrix.charpoly.univ ℂ (Fin n)).derivative n (n - 1)

theorem eval_characteristicResultant {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    MvPolynomial.eval (Function.uncurry M) (characteristicResultant n) =
      Polynomial.resultant M.charpoly M.charpoly.derivative n (n - 1) := by
  have hu : (Matrix.charpoly.univ ℂ (Fin n)).map
      (MvPolynomial.eval (Function.uncurry M)) = M.charpoly := by
    change (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).charpoly.map
      (MvPolynomial.eval (Function.uncurry M)) = M.charpoly
    rw [← Matrix.charpoly_map]
    congr 1
    ext i j
    simp [Matrix.mvPolynomialX]
  unfold characteristicResultant
  rw [← Polynomial.resultant_map_map, ← Polynomial.derivative_map, hu]

theorem diagonal_nat_charpoly_separable (n : ℕ) :
    (Matrix.diagonal (fun i : Fin n => (i.val : ℂ))).charpoly.Separable := by
  rw [Matrix.charpoly_diagonal]
  apply Polynomial.separable_prod_X_sub_C_iff.mpr
  intro i j hij
  apply Fin.ext
  change (i.val : ℂ) = (j.val : ℂ) at hij
  exact_mod_cast hij

theorem characteristicResultant_ne_zero (n : ℕ) : characteristicResultant n ≠ 0 := by
  let D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (i.val : ℂ))
  have hsep : D.charpoly.Separable := diagonal_nat_charpoly_separable n
  have hres : Polynomial.resultant D.charpoly D.charpoly.derivative n (n - 1) ≠ 0 := by
    have h := Polynomial.resultant_ne_zero D.charpoly D.charpoly.derivative hsep
    simpa only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      Polynomial.natDegree_derivative] using h
  intro hzero
  apply hres
  rw [← eval_characteristicResultant D, hzero, map_zero]

theorem charpoly_separable_of_resultant_ne_zero {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ)
    (h : MvPolynomial.eval (Function.uncurry M) (characteristicResultant n) ≠ 0) :
    M.charpoly.Separable := by
  rw [eval_characteristicResultant] at h
  have hres : Polynomial.resultant M.charpoly M.charpoly.derivative ≠ 0 := by
    simpa only [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin,
      Polynomial.natDegree_derivative] using h
  exact (Polynomial.isUnit_resultant_iff_isCoprime (Matrix.charpoly_monic M)).mp
    (isUnit_iff_ne_zero.mpr hres)

@[expose] noncomputable def flatCharacteristicResultant (n : ℕ) :
    MvPolynomial (Fin (n * n)) ℂ :=
  MvPolynomial.rename finProdFinEquiv (characteristicResultant n)

theorem flatCharacteristicResultant_ne_zero (n : ℕ) :
    flatCharacteristicResultant n ≠ 0 := by
  intro hzero
  apply characteristicResultant_ne_zero n
  apply (MvPolynomial.rename_injective
    (finProdFinEquiv : Fin n × Fin n ≃ Fin (n * n)) finProdFinEquiv.injective)
  simpa [flatCharacteristicResultant] using hzero

@[expose] def matrixFromEntryArray {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (sigma : ℂ) (x : Fin (n * n) → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => A i j + sigma * x (finProdFinEquiv (i, j))

theorem affineGaussian_charpoly_separable_ae {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma : ℂ) (hsigma : sigma ≠ 0)
    (mean : ℂ) (v : ℝ≥0) (hv : v ≠ 0) :
    (Measure.pi (fun _ : Fin (n * n) => complexGaussian mean v))
      {x | ¬ (matrixFromEntryArray A sigma x).charpoly.Separable} = 0 := by
  let mu := complexGaussian mean v
  let : NullSingletonClass mu := ⟨fun z => complexGaussian_singleton mean z v hv⟩
  let a : Fin (n * n) → ℂ := fun k =>
    A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  have hnull := affine_mvPolynomial_zero_set_null mu a sigma hsigma
    (flatCharacteristicResultant n) (flatCharacteristicResultant_ne_zero n)
  apply measure_mono_null ?_ hnull
  intro x hbad
  change MvPolynomial.eval (fun k => a k + sigma * x k) (flatCharacteristicResultant n) = 0
  by_contra hnonzero
  apply hbad
  apply charpoly_separable_of_resultant_ne_zero
  have heval : MvPolynomial.eval (fun k => a k + sigma * x k) (flatCharacteristicResultant n) =
      MvPolynomial.eval (Function.uncurry (matrixFromEntryArray A sigma x))
        (characteristicResultant n) := by
    unfold flatCharacteristicResultant
    rw [MvPolynomial.eval_rename]
    apply congrArg (fun values : Fin n × Fin n → ℂ =>
      MvPolynomial.eval values (characteristicResultant n))
    funext ij
    change A (finProdFinEquiv.symm (finProdFinEquiv ij)).1
      (finProdFinEquiv.symm (finProdFinEquiv ij)).2 + sigma * x (finProdFinEquiv ij) =
        A ij.1 ij.2 + sigma * x (finProdFinEquiv ij)
    rw [Equiv.symm_apply_apply]
  rw [heval] at hnonzero
  exact hnonzero

#print axioms eval_characteristicResultant
#print axioms diagonal_nat_charpoly_separable
#print axioms characteristicResultant_ne_zero
#print axioms charpoly_separable_of_resultant_ne_zero
#print axioms flatCharacteristicResultant_ne_zero
#print axioms affineGaussian_charpoly_separable_ae

end SchurFormal.Gaussian
