module

public import Schur.MatrixNewton
public import Schur.ResolventPerturbation
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Push

/-! The exact Bauer–Fike inclusion from diagonal resolvents and the
Neumann series. The perturbed matrix may be defective. -/

public section

open scoped Matrix.Norms.L2Operator

namespace SchurFormal.BauerFike

set_option backward.isDefEq.respectTransparency false

open MatrixNewton

theorem matrix_nearby_isUnit_of_strict_product {n : ℕ} (_hn : 0 < n)
    (X W : Matrix (Fin n) (Fin n) ℂ) (hX : IsUnit X)
    (hprod : spectralNorm X⁻¹ * spectralNorm (W - X) < 1) : IsUnit W := by
  let : Nonempty (Fin n) := ⟨⟨0, _hn⟩⟩
  simp only [spectralNorm_eq_l2_opNorm] at hprod
  let E := -(X⁻¹ * (W - X))
  have hE : ‖E‖ < 1 := by
    calc
      ‖E‖ = ‖X⁻¹ * (W - X)‖ := norm_neg _
      _ ≤ ‖X⁻¹‖ * ‖W - X‖ := norm_mul_le _ _
      _ < 1 := hprod
  have hEu := isUnit_one_sub_of_norm_lt_one hE
  have hXXi : X * X⁻¹ = 1 := X.mul_nonsing_inv (X.isUnit_iff_isUnit_det.mp hX)
  have hfactor : X * (1 - E) = W := by
    dsimp [E]
    rw [sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, hXXi, one_mul]
    abel
  exact hfactor ▸ hX.mul hEu

theorem diagonalized_resolvent_bound {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (K d : ℝ) (hd : 0 < d)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ K)
    (z : ℂ) (hsep : ∀ i, d ≤ ‖z - lam i‖) :
    IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - similarDiagonal V lam) ∧
      spectralNorm ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - similarDiagonal V lam)⁻¹) ≤ K / d := by
  have hnz : ∀ i, z - lam i ≠ 0 := by
    intro i hi
    have ht := hsep i
    rw [hi, norm_zero] at ht
    linarith
  have hinv : ∀ i, ‖(z - lam i)⁻¹‖ ≤ 1 / d := by
    intro i
    have ht := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num) hd (hsep i)
    simpa only [norm_inv, one_div] using ht
  rw [similarDiagonal_scalar_sub]
  refine ⟨similarDiagonal_isUnit V _ hnz, ?_⟩
  rw [similarDiagonal_inv V _ hnz]
  have ht := spectralNorm_similarDiagonal_le V _ K (1 / d) (by positivity) hV hinv
  simpa only [one_div, div_eq_mul_inv, one_mul] using ht

theorem bauerFike_spectrum_inclusion {n : ℕ} (hn : 0 < n)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (K : ℝ) (hK : 1 ≤ K)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ K)
    (F : Matrix (Fin n) (Fin n) ℂ) (z : ℂ)
    (hz : z ∈ spectrum ℂ (similarDiagonal V lam + F)) :
    ∃ i : Fin n, ‖z - lam i‖ ≤ K * spectralNorm F := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_contra hbad
  push Not at hbad
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n))
    (fun j => ‖z - lam j‖) Finset.univ_nonempty
  let d := ‖z - lam i‖
  have hrad : K * spectralNorm F < d := hbad i
  have hd : 0 < d := lt_of_le_of_lt (mul_nonneg (by linarith) (spectralNorm_nonneg F)) hrad
  obtain ⟨hu, hb⟩ := diagonalized_resolvent_bound V lam K d hd hV z
    (fun j => hmin j (Finset.mem_univ j))
  let X := z • (1 : Matrix (Fin n) (Fin n) ℂ) - similarDiagonal V lam
  let W := z • (1 : Matrix (Fin n) (Fin n) ℂ) - (similarDiagonal V lam + F)
  have hdiff : W - X = -F := by dsimp [W, X]; abel
  have hp : spectralNorm X⁻¹ * spectralNorm (W - X) < 1 := by
    rw [hdiff, spectralNorm_eq_l2_opNorm (-F), norm_neg, ← spectralNorm_eq_l2_opNorm]
    calc
      _ ≤ (K / d) * spectralNorm F := mul_le_mul_of_nonneg_right hb (spectralNorm_nonneg F)
      _ = (K * spectralNorm F) / d := by ring
      _ < 1 := (div_lt_one hd).mpr hrad
  have hWu := matrix_nearby_isUnit_of_strict_product hn X W hu hp
  exact (spectrum.mem_iff.mp hz) (by simpa only [Algebra.algebraMap_eq_smul_one] using hWu)

end SchurFormal.BauerFike
