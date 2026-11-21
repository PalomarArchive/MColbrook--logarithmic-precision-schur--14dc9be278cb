module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.Ring

/-! Logarithmic derivatives of split polynomials evaluated at arbitrary
complex matrices. The factors are inverted as actual nonsingular matrices. -/

public section

open Polynomial

namespace SchurFormal.MatrixNewtonHFC

@[expose] noncomputable def rootCofactor (f : ℂ[X]) (r : ℂ) : ℂ[X] :=
  C f.leadingCoeff * ((f.roots.erase r).map (fun z => X - C z)).prod

theorem rootCofactor_factor (f : ℂ[X]) (hf : f.Splits) (r : ℂ) (hr : r ∈ f.roots) :
    f = (X - C r) * rootCofactor f r := by
  have hp : (X - C r) * ((f.roots.erase r).map (fun z => X - C z)).prod =
      (f.roots.map (fun z => X - C z)).prod := Multiset.prod_map_erase (f := fun z : ℂ => (X : ℂ[X]) - C z) hr
  conv_lhs => rw [hf.eq_prod_roots, ← hp]
  dsimp [rootCofactor]
  ring

theorem rootCofactor_sum_derivative (f : ℂ[X]) (hf : f.Splits) :
    f.derivative = (f.roots.map (rootCofactor f)).sum := by
  have he : f.derivative = C f.leadingCoeff *
      (f.roots.map (fun r => ((f.roots.erase r).map (fun z => X - C z)).prod)).sum := by
    conv_lhs => rw [hf.eq_prod_roots]
    simp [Polynomial.derivative_prod]
  change f.derivative = (f.roots.map (fun r => C f.leadingCoeff *
    ((f.roots.erase r).map (fun z => X - C z)).prod)).sum
  rw [Multiset.sum_map_mul_left]
  exact he

theorem matrix_aeval_isUnit_of_root_shifts {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℂ) (f : ℂ[X]) (hf : f.Splits) (hf0 : f ≠ 0)
    (hroots : ∀ r ∈ f.roots, IsUnit (W - r • (1 : Matrix (Fin n) (Fin n) ℂ))) :
    IsUnit (aeval W f) := by
  have hprod (s : Multiset ℂ)
      (hs : ∀ r ∈ s, IsUnit (W - r • (1 : Matrix (Fin n) (Fin n) ℂ))) :
      IsUnit (aeval W ((s.map (fun z => X - C z)).prod)) := by
    induction s using Multiset.induction_on with
    | empty => simpa using (isUnit_one : IsUnit (1 : Matrix (Fin n) (Fin n) ℂ))
    | @cons r s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, map_mul]
      have hr := hs r (Multiset.mem_cons_self _ _)
      have ht := ih (fun z hz => hs z (Multiset.mem_cons_of_mem hz))
      simpa only [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] using hr.mul ht
  rw [hf.eq_prod_roots, map_mul]
  have hc : IsUnit ((algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ)) f.leadingCoeff) :=
    (isUnit_iff_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hf0)).map _
  have hc' : IsUnit (aeval W (C f.leadingCoeff)) := by
    simpa only [aeval_C] using hc
  exact hc'.mul (hprod f.roots hroots)

theorem matrix_aeval_rootCofactor {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℂ) (f : ℂ[X]) (hf : f.Splits) (r : ℂ)
    (hr : r ∈ f.roots) (hu : IsUnit (W - r • (1 : Matrix (Fin n) (Fin n) ℂ))) :
    aeval W (rootCofactor f r) =
      (W - r • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ * aeval W f := by
  have he := congrArg (aeval W) (rootCofactor_factor f hf r hr)
  simp only [map_mul, map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one] at he
  have hi : (W - r • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ *
      (W - r • (1 : Matrix (Fin n) (Fin n) ℂ)) = 1 :=
    Matrix.nonsing_inv_mul _ ((W - r • (1 : Matrix (Fin n) (Fin n) ℂ)).isUnit_iff_isUnit_det.mp hu)
  rw [he, ← mul_assoc, hi, one_mul]

/-- Matrix logarithmic derivative, with no diagonalisation or simplicity
assumption on the roots. Multiplicities are retained in the multiset sum. -/
theorem matrix_logarithmic_derivative {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℂ) (f : ℂ[X]) (hf : f.Splits) (hf0 : f ≠ 0)
    (hroots : ∀ r ∈ f.roots, IsUnit (W - r • (1 : Matrix (Fin n) (Fin n) ℂ))) :
    aeval W f.derivative * (aeval W f)⁻¹ =
      (f.roots.map (fun r => (W - r • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)).sum := by
  have hu := matrix_aeval_isUnit_of_root_shifts W f hf hf0 hroots
  have hi : aeval W f * (aeval W f)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((aeval W f).isUnit_iff_isUnit_det.mp hu)
  rw [rootCofactor_sum_derivative f hf, map_multiset_sum, Multiset.map_map,
    ← Multiset.sum_map_mul_right]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro r hr
  dsimp
  rw [matrix_aeval_rootCofactor W f hf r hr (hroots r hr), mul_assoc, hi, mul_one]

end SchurFormal.MatrixNewtonHFC
