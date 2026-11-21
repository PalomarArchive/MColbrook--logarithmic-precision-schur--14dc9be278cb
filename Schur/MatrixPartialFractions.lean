module

public import Schur.MatrixRationalNewton
public import Mathlib.Tactic.NoncommRing

/-! Exact partial fractions for the Newton rational function, evaluated at
an arbitrary matrix whose spectrum avoids the imaginary axis. -/

public section

open Polynomial
open scoped Matrix.Norms.L2Operator

namespace SchurFormal.MatrixNewtonHFC

theorem matrix_resolvent_polynomial_division {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℂ) (r : ℂ)
    (hu : IsUnit (W - r • (1 : Matrix (Fin n) (Fin n) ℂ))) :
    (1 - W ^ 2) * (W - r • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ =
      (1 - r ^ 2) • (W - r • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ - W - r • 1 := by
  have hi : (W - r • (1 : Matrix (Fin n) (Fin n) ℂ)) *
      (W - r • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((W - r • (1 : Matrix (Fin n) (Fin n) ℂ)).isUnit_iff_isUnit_det.mp hu)
  have hf : 1 - W ^ 2 = (1 - r ^ 2) • (1 : Matrix (Fin n) (Fin n) ℂ) -
      (W + r • 1) * (W - r • 1) := by
    simp only [sub_smul, one_smul, add_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, smul_smul, pow_two, smul_add]
    abel
  rw [hf, sub_mul, smul_mul_assoc, one_mul, mul_assoc, hi, mul_one]
  abel

theorem rationalNewton_partialFractions {n : ℕ} (m : ℕ) (hm : 0 < m)
    (W : Matrix (Fin n) (Fin n) ℂ) (hW : hasImaginaryResolvent W) :
    rationalNewton m W = W + (m : ℂ)⁻¹ •
      ((newtonDenominator m).roots.map (fun r =>
        (1 - r ^ 2) • (W - r • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ - W - r • 1)).sum := by
  let Q := aeval W (newtonDenominator m)
  have hroots : ∀ r ∈ (newtonDenominator m).roots,
      IsUnit (W - r • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
    intro r hr
    have hre := newtonDenominator_root_re_zero m hm r
      ((Polynomial.mem_roots (newtonDenominator_ne_zero m hm)).mp hr)
    simpa only [neg_sub] using (hW r hre).neg
  have hQ := (newton_polynomial_aeval_units m hm W hW).2
  have hQQi : aeval W (newtonDenominator m) * Q⁻¹ = 1 := Q.mul_nonsing_inv (Q.isUnit_iff_isUnit_det.mp hQ)
  have hlog := matrix_logarithmic_derivative W (newtonDenominator m) (IsAlgClosed.splits _)
    (newtonDenominator_ne_zero m hm) hroots
  have hp := congrArg (aeval W) (newtonPolynomial_derivative_identity m hm)
  simp only [map_mul, map_add, map_sub, map_pow, map_one, aeval_C, aeval_X,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hp
  have hmul := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M * Q⁻¹) hp
  simp only [add_mul, smul_mul_assoc, mul_assoc, hQQi, mul_one] at hmul
  change (m : ℂ) • rationalNewton m W = (m : ℂ) • W +
    (1 - W ^ 2) * (aeval W (newtonDenominator m).derivative * Q⁻¹) at hmul
  rw [hlog, ← Multiset.sum_map_mul_left] at hmul
  have hterms :
      ((newtonDenominator m).roots.map (fun r =>
        (1 - W ^ 2) * (W - r • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹)).sum =
      ((newtonDenominator m).roots.map (fun r =>
        (1 - r ^ 2) • (W - r • (1 : Matrix (Fin n) (Fin n) ℂ))⁻¹ - W - r • 1)).sum := by
    apply congrArg Multiset.sum
    apply Multiset.map_congr rfl
    intro r hr
    exact matrix_resolvent_polynomial_division W r (hroots r hr)
  rw [hterms] at hmul
  have hs := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => (m : ℂ)⁻¹ • M) hmul
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  simpa only [smul_add, smul_smul, inv_mul_cancel₀ hmC, one_smul] using hs

theorem spectralNorm_multiset_sum_le_card {n : ℕ} {α : Type*}
    (s : Multiset α) (g : α → Matrix (Fin n) (Fin n) ℂ) (D : ℝ)
    (h : ∀ r ∈ s, spectralNorm (g r) ≤ D) :
    spectralNorm ((s.map g).sum) ≤ (s.card : ℝ) * D := by
  induction s using Multiset.induction_on with
  | empty => simp [spectralNorm_eq_l2_opNorm]
  | @cons r s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ spectralNorm (g r) + spectralNorm ((s.map g).sum) := spectralNorm_add_le _ _
      _ ≤ D + (s.card : ℝ) * D := add_le_add (h r (Multiset.mem_cons_self _ _))
        (ih (fun z hz => h z (Multiset.mem_cons_of_mem hz)))
      _ = _ := by ring

end SchurFormal.MatrixNewtonHFC
