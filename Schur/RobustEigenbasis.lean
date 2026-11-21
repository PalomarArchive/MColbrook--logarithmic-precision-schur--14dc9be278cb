module

public import Schur.EigenbasisAssembly
public import Schur.BauerFike

/-! Robust eigenbasis conditioning, gap preservation and sharp label matching
from the manuscript's perturbation radius. -/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace SchurFormal.EigenvectorConstruction

set_option backward.isDefEq.respectTransparency false

open MatrixNewton BauerFike

theorem similarDiagonal_eigenvalue_mem_spectrum {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (i : Fin n) :
    lam i ∈ spectrum ℂ (similarDiagonal V lam) := by
  classical
  apply spectrum.mem_iff.mpr
  rw [Algebra.algebraMap_eq_smul_one]
  change ¬IsUnit (lam i • (1 : Matrix (Fin n) (Fin n) ℂ) - similarDiagonal V lam)
  intro hu
  rw [similarDiagonal_scalar_sub] at hu
  have hprod : (∏ j : Fin n, (lam i - lam j)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
  have hd : Matrix.det (similarDiagonal V (fun j => lam i - lam j)) = 0 := by
    simp only [similarDiagonal, Matrix.det_mul, Matrix.det_diagonal, hprod, mul_zero, zero_mul]
  have ht := (Matrix.isUnit_iff_isUnit_det (similarDiagonal V (fun j => lam i - lam j))).mp hu
  rw [hd] at ht
  exact not_isUnit_zero ht

theorem similarity_perturbation_norm {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (F : Matrix (Fin n) (Fin n) ℂ) (K : ℝ)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ K) :
    spectralNorm (((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) *
      F * (V : Matrix (Fin n) (Fin n) ℂ)) ≤ K * spectralNorm F := by
  rw [← unit_matrix_inv]
  calc
    _ ≤ spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹ * F) *
        spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) := spectralNorm_mul_le _ _
    _ ≤ (spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) * spectralNorm F) *
        spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) :=
      mul_le_mul_of_nonneg_right (spectralNorm_mul_le _ _) (spectralNorm_nonneg _)
    _ = (spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
        spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹)) * spectralNorm F := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hV (spectralNorm_nonneg F)

theorem similarDiagonal_product {n : ℕ}
    (V U : (Matrix (Fin n) (Fin n) ℂ)ˣ) (mu : Fin n → ℂ) :
    (V : Matrix (Fin n) (Fin n) ℂ) * similarDiagonal U mu *
      ((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) =
      similarDiagonal (V * U) mu := by
  simp only [similarDiagonal, mul_inv_rev, Units.val_mul, mul_assoc]

theorem product_eigenbasis_condition {n : ℕ}
    (V U : (Matrix (Fin n) (Fin n) ℂ)ˣ) (K : ℝ) (hK : 0 ≤ K)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ K)
    (hU : spectralNorm (U : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((U : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ 9 / 4) :
    spectralNorm ((V * U : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm (((V * U : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ 3 * K := by
  simp only [Units.val_mul, Matrix.mul_inv_rev]
  calc
    _ ≤ (spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) * spectralNorm (U : Matrix (Fin n) (Fin n) ℂ)) *
        (spectralNorm ((U : Matrix (Fin n) (Fin n) ℂ)⁻¹) * spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹)) :=
      mul_le_mul (spectralNorm_mul_le _ _) (spectralNorm_mul_le _ _)
        (spectralNorm_nonneg _) (mul_nonneg (spectralNorm_nonneg _) (spectralNorm_nonneg _))
    _ = (spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) * spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹)) *
        (spectralNorm (U : Matrix (Fin n) (Fin n) ℂ) * spectralNorm ((U : Matrix (Fin n) (Fin n) ℂ)⁻¹)) := by ring
    _ ≤ K * (9 / 4) := mul_le_mul hV hU
      (mul_nonneg (spectralNorm_nonneg _) (spectralNorm_nonneg _)) hK
    _ ≤ 3 * K := by linarith

/-- The perturbation radius gives a genuine eigenbasis, the original spectral
labels at Bauer--Fike accuracy, and at least half the original gap. -/
theorem robust_eigenbasis_and_matching {n : ℕ} (hn : 0 < n)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ)
    (F : Matrix (Fin n) (Fin n) ℂ) (K g : ℝ) (hK : 1 ≤ K) (hg : 0 < g)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ K)
    (hgap : ∀ i j, i ≠ j → g ≤ ‖lam i - lam j‖)
    (hsmall : K * spectralNorm F ≤ g / (16 * Real.sqrt (n : ℝ))) :
    ∃ (W : (Matrix (Fin n) (Fin n) ℂ)ˣ) (mu : Fin n → ℂ),
      similarDiagonal V lam + F = similarDiagonal W mu ∧
      spectralNorm (W : Matrix (Fin n) (Fin n) ℂ) *
        spectralNorm ((W : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ 3 * K ∧
      Function.Injective mu ∧
      (∀ i, ‖mu i - lam i‖ ≤ K * spectralNorm F) ∧
      (∀ i j, i ≠ j → g / 2 ≤ ‖mu i - mu j‖) := by
  classical
  let E : Matrix (Fin n) (Fin n) ℂ :=
    ((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) * F *
      (V : Matrix (Fin n) (Fin n) ℂ)
  have hEn : spectralNorm E ≤ K * spectralNorm F := similarity_perturbation_norm V F K hV
  obtain ⟨U, mu, hdiag, hcond, hinj, hmu, hmuGap⟩ :=
    exists_nearby_diagonalization hn lam E g hg hgap (hEn.trans hsmall)
  have hVV : (V : Matrix (Fin n) (Fin n) ℂ) *
      ((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) = 1 := V.val_inv
  have hViV : ((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) *
      (V : Matrix (Fin n) (Fin n) ℂ) = 1 := V.inv_val
  have htransfer : similarDiagonal V lam + F = similarDiagonal (V * U) mu := by
    rw [← similarDiagonal_product V U mu, ← hdiag, Matrix.mul_add, Matrix.add_mul]
    have he : (V : Matrix (Fin n) (Fin n) ℂ) * E *
        ((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) = F := by
      dsimp [E]
      simp only [mul_assoc, hVV, mul_one]
      rw [← mul_assoc, hVV, one_mul]
    rw [he]
    rfl
  have he16 : K * spectralNorm F ≤ g / 16 := by
    have ht := (small_perturbation_ratio hn (K * spectralNorm F) g
      (mul_nonneg (by linarith) (spectralNorm_nonneg F)) hg hsmall).1
    have ht' := (div_le_iff₀ hg).mp ht
    linarith
  have hmatch (i : Fin n) : ‖mu i - lam i‖ ≤ K * spectralNorm F := by
    have hspec : mu i ∈ spectrum ℂ (similarDiagonal V lam + F) := by
      rw [htransfer]
      exact similarDiagonal_eigenvalue_mem_spectrum (V * U) mu i
    obtain ⟨j, hj⟩ := bauerFike_spectrum_inclusion hn V lam K hK hV F (mu i) hspec
    have hji : j = i := by
      by_contra hne
      have hgij := hgap i j (Ne.symm hne)
      have hcoarse : ‖lam i - mu i‖ ≤ 2 * K * spectralNorm F := by
        rw [norm_sub_rev]
        have ht := hmu i
        nlinarith
      have htri : ‖lam i - lam j‖ ≤ ‖lam i - mu i‖ + ‖mu i - lam j‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (lam i - mu i) (mu i - lam j)
      linarith
    simpa only [hji] using hj
  exact ⟨V * U, mu, htransfer,
    product_eigenbasis_condition V U K (by linarith) hV hcond, hinj, hmatch, hmuGap⟩

end SchurFormal.EigenvectorConstruction
