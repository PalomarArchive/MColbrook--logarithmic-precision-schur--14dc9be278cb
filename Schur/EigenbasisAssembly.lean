module

public import Schur.EigenvectorConstruction
public import Schur.ResolventPerturbation

/-! The separately constructed eigenvectors form an invertible basis. The
square-root dimension factor is controlled by the actual column bound. -/

public section

open WithLp
open scoped Matrix Matrix.Norms.L2Operator

namespace SchurFormal.EigenvectorConstruction

set_option backward.isDefEq.respectTransparency false

open MatrixNewton

theorem sqrt_card_ge_one {n : ℕ} (hn : 0 < n) : 1 ≤ Real.sqrt (n : ℝ) := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  simpa using Real.sqrt_le_sqrt hnR

theorem small_perturbation_ratio {n : ℕ} (hn : 0 < n)
    (e g : ℝ) (he : 0 ≤ e) (hg : 0 < g)
    (hsmall : e ≤ g / (16 * Real.sqrt (n : ℝ))) :
    e / g ≤ 1 / 16 ∧ Real.sqrt (n : ℝ) * (2 * e / g) ≤ 1 / 8 := by
  have hs := sqrt_card_ge_one hn
  have hs0 : 0 < Real.sqrt (n : ℝ) := lt_of_lt_of_le (by norm_num) hs
  have ht : e * (16 * Real.sqrt (n : ℝ)) ≤ g := (le_div_iff₀ (by positivity)).mp hsmall
  constructor
  · apply (div_le_iff₀ hg).mpr
    nlinarith [mul_nonneg he (sub_nonneg.mpr hs)]
  · rw [← mul_div_assoc]
    apply (div_le_iff₀ hg).mpr
    nlinarith

theorem near_identity_inverse_bounds {n : ℕ} (hn : 0 < n)
    (Y : Matrix (Fin n) (Fin n) ℂ) (hY : spectralNorm Y ≤ 1 / 8) :
    IsUnit (1 + Y) ∧ spectralNorm (1 + Y) ≤ 9 / 8 ∧
      spectralNorm (1 + Y)⁻¹ ≤ 2 := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hdist : spectralNorm ((1 + Y) - 1) ≤ 1 / (2 * (1 : ℝ)) := by
    simpa only [add_sub_cancel_left] using hY.trans (by norm_num : (1 / 8 : ℝ) ≤ 1 / (2 * 1))
  obtain ⟨hu, hi⟩ := matrixNearbyInverseBound hn 1 (1 + Y) 1 (by norm_num) isUnit_one
    (by simp [spectralNorm_one]) hdist
  refine ⟨hu, ?_, by simpa using hi⟩
  have hb := spectralNorm_add_le (1 : Matrix (Fin n) (Fin n) ℂ) Y
  rw [spectralNorm_one] at hb
  linarith

theorem nearby_eigenvalue_bound {n : ℕ}
    (E : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) (y : EuclideanSpace ℂ (Fin n))
    (hy : ‖y‖ ≤ 1) :
    ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) E (coordinateVector i + y)) i‖ ≤
      2 * spectralNorm E := by
  calc
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) E (coordinateVector i + y)‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) E‖ * ‖coordinateVector i + y‖ :=
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) E).le_opNorm _
    _ ≤ spectralNorm E * (1 + ‖y‖) := by
      rw [← spectralNorm_eq_opNorm]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [coordinateVector_norm] using norm_add_le (coordinateVector i) y)
        (spectralNorm_nonneg E)
    _ ≤ 2 * spectralNorm E := by nlinarith [spectralNorm_nonneg E]

/-- The diagonal matrix plus an arbitrary sufficiently small perturbation has
an explicitly constructed eigenbasis of condition number at most 9/4. -/
theorem exists_nearby_diagonalization {n : ℕ} (hn : 0 < n)
    (lam : Fin n → ℂ) (E : Matrix (Fin n) (Fin n) ℂ) (g : ℝ) (hg : 0 < g)
    (hgap : ∀ i j, i ≠ j → g ≤ ‖lam i - lam j‖)
    (hsmall : spectralNorm E ≤ g / (16 * Real.sqrt (n : ℝ))) :
    ∃ (U : (Matrix (Fin n) (Fin n) ℂ)ˣ) (mu : Fin n → ℂ),
      Matrix.diagonal lam + E = similarDiagonal U mu ∧
      spectralNorm (U : Matrix (Fin n) (Fin n) ℂ) *
        spectralNorm ((U : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ 9 / 4 ∧
      Function.Injective mu ∧
      (∀ i, ‖mu i - lam i‖ ≤ 2 * spectralNorm E) ∧
      (∀ i j, i ≠ j → g / 2 ≤ ‖mu i - mu j‖) := by
  classical
  have hr := small_perturbation_ratio hn (spectralNorm E) g (spectralNorm_nonneg E) hg hsmall
  have hex (i : Fin n) := exists_nearby_eigenvector lam E i g hg
    (fun k hk => hgap k i hk) hr.1
  choose y hy hyi heig using hex
  let Y : Matrix (Fin n) (Fin n) ℂ := fun k i => y i k
  let U : Matrix (Fin n) (Fin n) ℂ := 1 + Y
  let mu : Fin n → ℂ := fun i => lam i +
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) E (coordinateVector i + y i)) i
  have hYcol (i : Fin n) : qrColumn Y i = y i := by ext k; rfl
  have hYn : spectralNorm Y ≤ 1 / 8 := by
    have hb := spectralNorm_le_sqrt_card_mul_column_bound Y (2 * spectralNorm E / g)
      (div_nonneg (mul_nonneg (by norm_num) (spectralNorm_nonneg E)) hg.le)
      (fun i => by rw [hYcol]; exact hy i)
    exact hb.trans hr.2
  obtain ⟨hU, hUn, hUi⟩ := near_identity_inverse_bounds hn Y hYn
  have hcol (i : Fin n) : (toLp 2 (U.col i) : EuclideanSpace ℂ (Fin n)) =
      coordinateVector i + y i := by
    ext k
    simp [U, Y, coordinateVector, Matrix.one_apply, PiLp.single_apply]
  have hmul : (Matrix.diagonal lam + E) * U = U * Matrix.diagonal mu := by
    ext k i
    have ht := congrArg (fun x : EuclideanSpace ℂ (Fin n) => x k) (heig i)
    change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal lam + E)
      (coordinateVector i + y i)) k = mu i * (coordinateVector i + y i) k at ht
    rw [← hcol i] at ht
    change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal lam + E)
      (toLp 2 (U.col i))) k = mu i * U k i at ht
    rw [Matrix.toEuclideanCLM_toLp] at ht
    rw [Matrix.mul_diagonal]
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Matrix.col_apply, mul_comm] using ht
  let UU : (Matrix (Fin n) (Fin n) ℂ)ˣ := hU.unit
  have hUU : (UU : Matrix (Fin n) (Fin n) ℂ) = U := hU.unit_spec
  have hdiag : Matrix.diagonal lam + E = similarDiagonal UU mu := by
    have hright : U * U⁻¹ = 1 := U.mul_nonsing_inv (U.isUnit_iff_isUnit_det.mp hU)
    dsimp [similarDiagonal]
    rw [hUU, ← unit_matrix_inv]
    rw [hUU]
    calc
      _ = (Matrix.diagonal lam + E) * (U * U⁻¹) := by rw [hright, mul_one]
      _ = ((Matrix.diagonal lam + E) * U) * U⁻¹ := by rw [mul_assoc]
      _ = (U * Matrix.diagonal mu) * U⁻¹ := by rw [hmul]
  have hmu (i : Fin n) : ‖mu i - lam i‖ ≤ 2 * spectralNorm E := by
    dsimp [mu]
    rw [add_sub_cancel_left]
    apply nearby_eigenvalue_bound E i (y i)
    have hg16 : spectralNorm E ≤ g / 16 := by
      have ht := (div_le_iff₀ hg).mp hr.1
      linarith
    have hrad : 2 * spectralNorm E / g ≤ 1 := by
      apply (div_le_iff₀ hg).mpr
      linarith
    exact (hy i).trans hrad
  have hmuGap (i j : Fin n) (hij : i ≠ j) : g / 2 ≤ ‖mu i - mu j‖ := by
    have he16 : spectralNorm E ≤ g / 16 := by
      have ht := (div_le_iff₀ hg).mp hr.1
      linarith
    have ht : ‖lam i - lam j‖ ≤ ‖lam i - mu i‖ + ‖mu i - mu j‖ + ‖mu j - lam j‖ := by
      calc
        _ = ‖(lam i - mu i) + (mu i - mu j) + (mu j - lam j)‖ := by congr 1; ring
        _ ≤ ‖(lam i - mu i) + (mu i - mu j)‖ + ‖mu j - lam j‖ := norm_add_le _ _
        _ ≤ _ := add_le_add (norm_add_le _ _) (le_refl _)
    have hmi : ‖lam i - mu i‖ = ‖mu i - lam i‖ := norm_sub_rev _ _
    rw [hmi] at ht
    have hgapij := hgap i j hij
    have hmui := hmu i
    have hmuj := hmu j
    linarith
  refine ⟨UU, mu, hdiag, ?_, ?_, hmu, hmuGap⟩
  · rw [hUU]
    have ht := mul_le_mul hUn hUi (spectralNorm_nonneg U⁻¹) (by norm_num : (0 : ℝ) ≤ 9 / 8)
    norm_num at ht ⊢
    exact ht
  · intro i j hij
    by_contra hne
    have ht := hmuGap i j hne
    rw [hij, sub_self, norm_zero] at ht
    linarith

end SchurFormal.EigenvectorConstruction
