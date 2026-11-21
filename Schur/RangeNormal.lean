module

public import Schur.RangeColumnCover
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Unit normals exist for any family shorter than the ambient dimension,
including dependent families. These deterministic statements support the
conditional Gaussian range estimate. -/

public section

open scoped InnerProductSpace

namespace SchurFormal

set_option backward.isDefEq.respectTransparency false

theorem exists_unit_normal_of_card_lt_finrank {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (Y : ι → F) (hdim : Fintype.card ι < Module.finrank ℂ F) :
    ∃ q : F, ‖q‖ = 1 ∧ ∀ i, ⟪q, Y i⟫_ℂ = 0 := by
  let T : F →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun q i => ⟪Y i, q⟫_ℂ
      map_add' := by
        intro x y
        funext i
        change ⟪Y i, x + y⟫_ℂ = ⟪Y i, x⟫_ℂ + ⟪Y i, y⟫_ℂ
        exact inner_add_right _ _ _
      map_smul' := by
        intro c x
        funext i
        change ⟪Y i, c • x⟫_ℂ = c * ⟪Y i, x⟫_ℂ
        exact inner_smul_right _ _ _ }
  have hker : T.ker ≠ ⊥ := by
    intro he
    have hi : Function.Injective T := LinearMap.ker_eq_bot.mp he
    have hle := LinearMap.finrank_le_finrank_of_injective hi
    rw [Module.finrank_pi] at hle
    omega
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff T.ker).mp hker
  have hvT : T v = 0 := hv
  let q := (‖v‖ : ℂ)⁻¹ • v
  have hq : ‖q‖ = 1 := by
    dsimp [q]
    rw [norm_smul, norm_inv]
    simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg v)]
    exact inv_mul_cancel₀ (ne_of_gt (norm_pos_iff.mpr hv0))
  refine ⟨q, hq, ?_⟩
  intro i
  have hi : ⟪Y i, v⟫_ℂ = 0 := congrFun hvT i
  have hqi : ⟪Y i, q⟫_ℂ = 0 := by
    dsimp [q]
    rw [inner_smul_right, hi, mul_zero]
  exact inner_eq_zero_symm.mp hqi

theorem exists_unit_normal_to_other_columns {r : ℕ} (hr : 0 < r) {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
    (hfin : Module.finrank ℂ F = r) (Y : Fin r → F) (j : Fin r) :
    ∃ q : F, ‖q‖ = 1 ∧ ∀ i : Fin r, i ≠ j → ⟪q, Y i⟫_ℂ = 0 := by
  cases r with
  | zero => omega
  | succ k =>
    have hd : Fintype.card (Fin k) < Module.finrank ℂ F := by simp [hfin]
    obtain ⟨q, hq, ho⟩ := exists_unit_normal_of_card_lt_finrank
      (fun i : Fin k => Y (j.succAbove i)) hd
    refine ⟨q, hq, ?_⟩
    intro i hi
    obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hi
    rw [← ha]
    exact ho a

theorem norm_inner_le_column_residual {r : ℕ} {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (Y : Fin r → F) (j : Fin r) (q : F) (hq : ‖q‖ = 1)
    (horth : ∀ i : Fin r, i ≠ j → ⟪q, Y i⟫_ℂ = 0) (a : Fin r → ℂ) :
    ‖⟪q, Y j⟫_ℂ‖ ≤ ‖Y j - ∑ i ∈ (Finset.univ : Finset (Fin r)).erase j, a i • Y i‖ := by
  classical
  have hs : ⟪q, ∑ i ∈ (Finset.univ : Finset (Fin r)).erase j, a i • Y i⟫_ℂ = 0 := by
    rw [inner_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [inner_smul_right, horth i (Finset.mem_erase.mp hi).1, mul_zero]
  have he : ⟪q, Y j - ∑ i ∈ (Finset.univ : Finset (Fin r)).erase j, a i • Y i⟫_ℂ =
      ⟪q, Y j⟫_ℂ := by rw [inner_sub_right, hs, sub_zero]
  have ht := norm_inner_le_norm (𝕜 := ℂ) q
    (Y j - ∑ i ∈ (Finset.univ : Finset (Fin r)).erase j, a i • Y i)
  rw [he, hq, one_mul] at ht
  exact ht

end SchurFormal
