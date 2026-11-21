module

public import Schur.EigenvectorFixedPoint
public import Schur.MatrixNewton
public import Schur.FrobeniusMask

/-! A constructive small-perturbation eigenvector lemma. A reduced diagonal
inverse supplies the contraction, rather than an assumed perturbed eigenbasis. -/

public section

open WithLp
open scoped Matrix Matrix.Norms.L2Operator

namespace SchurFormal.EigenvectorConstruction

set_option backward.isDefEq.respectTransparency false

open EigenvectorFixedPoint MatrixNewton

@[expose] noncomputable def coordinateVector {n : ℕ} (i : Fin n) :
    EuclideanSpace ℂ (Fin n) := PiLp.single 2 i 1

theorem coordinateVector_norm {n : ℕ} (i : Fin n) : ‖coordinateVector i‖ = 1 := by
  simp [coordinateVector]

theorem coordinateVector_inner {n : ℕ} (i : Fin n) (x : EuclideanSpace ℂ (Fin n)) :
    inner ℂ (coordinateVector i) x = x i := by
  classical
  simp [coordinateVector, PiLp.inner_apply]

theorem coordinate_innerSL_norm_le {n : ℕ} (i : Fin n) :
    ‖innerSL ℂ (coordinateVector i)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖inner ℂ (coordinateVector i) x‖ ≤ 1 * ‖x‖
  simpa only [coordinateVector_norm, one_mul] using
    (norm_inner_le_norm (𝕜 := ℂ) (coordinateVector i) x)

@[expose] noncomputable def reducedInverseDiagonal {n : ℕ}
    (lam : Fin n → ℂ) (i : Fin n) : Fin n → ℂ :=
  fun k => if k = i then 0 else (lam k - lam i)⁻¹

theorem reducedInverse_norm_bound {n : ℕ} (lam : Fin n → ℂ)
    (i : Fin n) (g : ℝ) (hg : 0 < g)
    (hgap : ∀ k, k ≠ i → g ≤ ‖lam k - lam i‖) :
    ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal (reducedInverseDiagonal lam i))‖ ≤ 1 / g := by
  rw [← spectralNorm_eq_opNorm]
  refine spectralNorm_diagonal_le (reducedInverseDiagonal lam i) (1 / g) (by positivity) ?_
  intro k
  by_cases hk : k = i
  · simp [reducedInverseDiagonal, hk, le_of_lt hg]
  · simp only [reducedInverseDiagonal, ite_eq_right (fun h => False.elim (hk h)), norm_inv, one_div]
    exact (inv_le_inv₀ (lt_of_lt_of_le hg (hgap k hk)) hg).mpr (hgap k hk)

theorem reducedInverse_coordinate {n : ℕ} (lam : Fin n → ℂ)
    (i : Fin n) (x : EuclideanSpace ℂ (Fin n)) (k : Fin n) :
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal (reducedInverseDiagonal lam i)) x) k =
      reducedInverseDiagonal lam i k * x k := by
  rw [Matrix.ofLp_toEuclideanCLM]
  simp [Matrix.mulVec_diagonal]

/-- Each separated diagonal entry has a genuine nearby eigenvector with its
corresponding coordinate fixed to one. The perturbation may be nonnormal. -/
theorem exists_nearby_eigenvector {n : ℕ} (lam : Fin n → ℂ)
    (E : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) (g : ℝ) (hg : 0 < g)
    (hgap : ∀ k, k ≠ i → g ≤ ‖lam k - lam i‖)
    (hsmall : spectralNorm E / g ≤ 1 / 16) :
    ∃ y : EuclideanSpace ℂ (Fin n),
      ‖y‖ ≤ 2 * spectralNorm E / g ∧ y i = 0 ∧
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal lam + E) (coordinateVector i + y) =
        (lam i + (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) E (coordinateVector i + y)) i) •
          (coordinateVector i + y) := by
  classical
  let D := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal (reducedInverseDiagonal lam i))
  let Eop := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) E
  let ell := innerSL ℂ (coordinateVector i)
  have hD : ‖D‖ ≤ 1 / g := reducedInverse_norm_bound lam i g hg hgap
  have hE : ‖Eop‖ = spectralNorm E := (spectralNorm_eq_opNorm E).symm
  have hprod : ‖D‖ * ‖Eop‖ ≤ spectralNorm E / g := by
    rw [hE, div_eq_mul_inv]
    calc
      _ ≤ (1 / g) * spectralNorm E := mul_le_mul_of_nonneg_right hD (spectralNorm_nonneg E)
      _ = _ := by ring
  obtain ⟨y, hy, hfix⟩ := exists_correction_fixedPoint D Eop ell
    (coordinate_innerSL_norm_le i) (coordinateVector i) (coordinateVector_norm i).le
    (hprod.trans hsmall)
  have hcoords (k : Fin n) :
      y k = reducedInverseDiagonal lam i k *
        (((Eop (coordinateVector i + y)) i) * y k - (Eop (coordinateVector i + y)) k) := by
    have ht := congrArg (fun x : EuclideanSpace ℂ (Fin n) => x k) hfix.symm
    change y k = (D ((ell (Eop (coordinateVector i + y))) • y - Eop (coordinateVector i + y))) k at ht
    rw [show D = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal (reducedInverseDiagonal lam i)) from rfl, reducedInverse_coordinate] at ht
    change y k = reducedInverseDiagonal lam i k *
      (inner ℂ (coordinateVector i) (Eop (coordinateVector i + y)) * y k - (Eop (coordinateVector i + y)) k) at ht
    rwa [coordinateVector_inner] at ht
  have hyi : y i = 0 := by simpa [reducedInverseDiagonal] using hcoords i
  have hybound : ‖y‖ ≤ 2 * spectralNorm E / g := by
    calc
      _ ≤ 2 * (‖D‖ * ‖Eop‖) := hy
      _ ≤ 2 * (spectralNorm E / g) := by linarith
      _ = _ := by ring
  refine ⟨y, hybound, hyi, ?_⟩
  apply WithLp.ofLp_injective
  funext k
  have heval : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal lam + E) (coordinateVector i + y)) k =
      lam k * ((coordinateVector i) k + y k) + (Eop (coordinateVector i + y)) k := by
    rw [Matrix.ofLp_toEuclideanCLM]
    change ((Matrix.diagonal lam + E) *ᵥ (coordinateVector i + y).ofLp) k = _
    rw [Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal]
    rfl
  change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal lam + E) (coordinateVector i + y)) k = _
  rw [heval]
  change _ = (lam i + (Eop (coordinateVector i + y)) i) * ((coordinateVector i) k + y k)
  by_cases hk : k = i
  · subst k
    simp [hyi, coordinateVector]
  · have hneq : lam k - lam i ≠ 0 := by
      intro hz
      have ht := hgap k hk
      rw [hz, norm_zero] at ht
      linarith
    have ht := hcoords k
    simp only [reducedInverseDiagonal, ite_eq_right (fun h => False.elim (hk h))] at ht
    have hm : (lam k - lam i) * y k =
        (Eop (coordinateVector i + y)) i * y k - (Eop (coordinateVector i + y)) k := by
      calc
        _ = (lam k - lam i) * ((lam k - lam i)⁻¹ *
          ((Eop (coordinateVector i + y)) i * y k - (Eop (coordinateVector i + y)) k)) :=
            congrArg (fun t => (lam k - lam i) * t) ht
        _ = _ := by rw [← mul_assoc, mul_inv_cancel₀ hneq, one_mul]
    have hu : (coordinateVector i) k = 0 := by simp [coordinateVector, hk]
    rw [hu, zero_add]
    linear_combination hm

end SchurFormal.EigenvectorConstruction
