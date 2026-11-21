module

public import Schur.SpectralNorm
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

public section

open scoped Matrix Matrix.Norms.L2Operator Ring

namespace SchurFormal

set_option backward.isDefEq.respectTransparency false

/-- The geometric-series inverse has norm at most two on the closed half unit ball. -/
theorem neumann_inverse_half {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
    [NormOneClass R] (E : R) (hE : ‖E‖ ≤ (1 / 2 : ℝ)) :
    IsUnit (1 - E) ∧ ‖(1 - E)⁻¹ʳ‖ ≤ 2 := by
  have hlt : ‖E‖ < 1 := lt_of_le_of_lt hE (by norm_num)
  refine ⟨isUnit_one_sub_of_norm_lt_one hlt, ?_⟩
  rw [← geom_series_eq_inverse E hlt]
  have ht := tsum_geometric_le_of_norm_lt_one E hlt
  have hpos : 0 < 1 - ‖E‖ := by linarith
  have hhalf : (1 / 2 : ℝ) ≤ 1 - ‖E‖ := by linarith
  have hi : (1 - ‖E‖)⁻¹ ≤ (2 : ℝ) := by
    calc
      (1 - ‖E‖)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := by gcongr
      _ = 2 := by norm_num
  simp only [norm_one, sub_self, zero_add] at ht
  exact ht.trans hi

/-- A perturbation of size at most half the reciprocal inverse bound is invertible.
This estimate uses the Euclidean operator norm in every matrix dimension. -/
theorem matrixNearbyInverseBound {n : ℕ} (hn : 0 < n)
    (X W : Matrix (Fin n) (Fin n) ℂ) (R : ℝ) (hR : 0 < R)
    (hX : IsUnit X) (hXi : spectralNorm X⁻¹ ≤ R)
    (hWX : spectralNorm (W - X) ≤ 1 / (2 * R)) :
    IsUnit W ∧ spectralNorm W⁻¹ ≤ 2 * R := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  simp only [spectralNorm_eq_l2_opNorm] at hXi hWX ⊢
  let E := -(X⁻¹ * (W - X))
  have hEnorm : ‖E‖ ≤ (1 / 2 : ℝ) := by
    calc
      ‖E‖ = ‖X⁻¹ * (W - X)‖ := norm_neg _
      _ ≤ ‖X⁻¹‖ * ‖W - X‖ := norm_mul_le _ _
      _ ≤ R * (1 / (2 * R)) := mul_le_mul hXi hWX (norm_nonneg _) (le_of_lt hR)
      _ = 1 / 2 := by field_simp
  obtain ⟨hEunit, hEi⟩ := neumann_inverse_half E hEnorm
  have hXXi : X * X⁻¹ = 1 := X.mul_nonsing_inv (X.isUnit_iff_isUnit_det.mp hX)
  have hfactor : X * (1 - E) = W := by
    dsimp [E]
    rw [sub_neg_eq_add, mul_add, mul_one, ← mul_assoc, hXXi, one_mul]
    abel
  have hWunit : IsUnit W := hfactor ▸ hX.mul hEunit
  refine ⟨hWunit, ?_⟩
  rw [← hfactor, Matrix.mul_inv_rev]
  calc
    ‖(1 - E)⁻¹ * X⁻¹‖ ≤ ‖(1 - E)⁻¹‖ * ‖X⁻¹‖ := norm_mul_le _ _
    _ ≤ 2 * R := by
      rw [Matrix.nonsing_inv_eq_ringInverse]
      exact mul_le_mul hEi hXi (norm_nonneg _) (by norm_num)

/-- The resolvent remains defined on the manuscript's radius, with the stated bound. -/
theorem resolventNearbyBound {n : ℕ} (hn : 0 < n)
    (X W : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (K B : ℝ)
    (hK : 0 < K) (hB : 0 < B)
    (hX : IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - X))
    (hXi : spectralNorm (z • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ ≤ 2 * K * B)
    (hWX : spectralNorm (W - X) ≤ 1 / (4 * K * B)) :
    IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - W) ∧
      spectralNorm (z • (1 : Matrix (Fin n) (Fin n) ℂ) - W)⁻¹ ≤ 4 * K * B := by
  have hdiff : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - W) -
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) - X) = -(W - X) := by abel
  have hd : spectralNorm ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - W) -
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) - X)) ≤ 1 / (2 * (2 * K * B)) := by
    rw [hdiff, spectralNorm_eq_l2_opNorm, norm_neg, ← spectralNorm_eq_l2_opNorm]
    convert hWX using 1; ring
  obtain ⟨hu, hb⟩ := matrixNearbyInverseBound hn
    (z • (1 : Matrix (Fin n) (Fin n) ℂ) - X)
    (z • (1 : Matrix (Fin n) (Fin n) ℂ) - W)
    (2 * K * B) (by positivity) hX hXi hd
  exact ⟨hu, by convert hb using 1; ring⟩

/-- Resolvent differences obey the product of the two inverse bounds. -/
theorem matrixInverseDifferenceBound {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) ℂ) (R S : ℝ)
    (hX : IsUnit X) (hY : IsUnit Y)
    (hXi : spectralNorm X⁻¹ ≤ R) (hYi : spectralNorm Y⁻¹ ≤ S) :
    spectralNorm (X⁻¹ - Y⁻¹) ≤ R * S * spectralNorm (X - Y) := by
  have hR : 0 ≤ R := (spectralNorm_nonneg _).trans hXi
  have hsub : spectralNorm (Y - X) = spectralNorm (X - Y) := by
    simp only [spectralNorm_eq_l2_opNorm, norm_sub_rev]
  rw [Matrix.inv_sub_inv ⟨fun _ => hY, fun _ => hX⟩]
  calc
    spectralNorm (X⁻¹ * (Y - X) * Y⁻¹) ≤
        spectralNorm (X⁻¹ * (Y - X)) * spectralNorm Y⁻¹ := spectralNorm_mul_le _ _
    _ ≤ (spectralNorm X⁻¹ * spectralNorm (Y - X)) * spectralNorm Y⁻¹ :=
      mul_le_mul_of_nonneg_right (spectralNorm_mul_le _ _) (spectralNorm_nonneg _)
    _ ≤ (R * spectralNorm (Y - X)) * S := by
      exact mul_le_mul
        (mul_le_mul_of_nonneg_right hXi (spectralNorm_nonneg _)) hYi
        (spectralNorm_nonneg _) (mul_nonneg hR (spectralNorm_nonneg _))
    _ = R * S * spectralNorm (X - Y) := by rw [hsub]; ring

/-- The pointwise two-resolvent estimate on the prescribed perturbation ball. -/
theorem resolventDifferenceBound {n : ℕ} (hn : 0 < n)
    (X W₁ W₂ : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) (K B : ℝ)
    (hK : 0 < K) (hB : 0 < B)
    (hX : IsUnit (z • (1 : Matrix (Fin n) (Fin n) ℂ) - X))
    (hXi : spectralNorm (z • (1 : Matrix (Fin n) (Fin n) ℂ) - X)⁻¹ ≤ 2 * K * B)
    (hW₁ : spectralNorm (W₁ - X) ≤ 1 / (4 * K * B))
    (hW₂ : spectralNorm (W₂ - X) ≤ 1 / (4 * K * B)) :
    spectralNorm ((z • (1 : Matrix (Fin n) (Fin n) ℂ) - W₁)⁻¹ -
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) - W₂)⁻¹) ≤
      16 * K ^ 2 * B ^ 2 * spectralNorm (W₁ - W₂) := by
  obtain ⟨hu₁, hb₁⟩ := resolventNearbyBound hn X W₁ z K B hK hB hX hXi hW₁
  obtain ⟨hu₂, hb₂⟩ := resolventNearbyBound hn X W₂ z K B hK hB hX hXi hW₂
  have hd : (z • (1 : Matrix (Fin n) (Fin n) ℂ) - W₁) -
      (z • (1 : Matrix (Fin n) (Fin n) ℂ) - W₂) = -(W₁ - W₂) := by abel
  have hb := matrixInverseDifferenceBound
    (z • (1 : Matrix (Fin n) (Fin n) ℂ) - W₁)
    (z • (1 : Matrix (Fin n) (Fin n) ℂ) - W₂)
    (4 * K * B) (4 * K * B) hu₁ hu₂ hb₁ hb₂
  rw [hd, spectralNorm_eq_l2_opNorm (-(W₁ - W₂)), norm_neg,
    ← spectralNorm_eq_l2_opNorm] at hb
  convert hb using 1; ring


end SchurFormal
