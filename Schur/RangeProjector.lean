module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith

/-! Deterministic covariance bound for an arbitrary oblique projector.
The range is parameterised by an exact isometry, without an SVD assumption. -/

public section

open scoped InnerProductSpace

namespace SchurFormal

set_option backward.isDefEq.respectTransparency false

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem projector_apply_eq_self_on_range (P : F →L[ℂ] F) (hP : P.comp P = P)
    (y : F) (hy : y ∈ P.range) : P y = y := by
  obtain ⟨x, rfl⟩ := hy
  have ht := congrArg (fun T : F →L[ℂ] F => T x) hP
  change P (P x) = P x
  simpa only [ContinuousLinearMap.comp_apply] using ht

theorem adjoint_lower_bound_of_fixed_point (P : F →L[ℂ] F) (y : F) (hy : P y = y) :
    ‖y‖ ≤ ‖P.adjoint y‖ := by
  have hi : ⟪P.adjoint y, y⟫_ℂ = ⟪y, y⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_left, hy]
  have hs := norm_inner_le_norm (𝕜 := ℂ) (P.adjoint y) y
  rw [hi, inner_self_eq_norm_sq_to_K] at hs
  have hs' : ‖y‖ ^ 2 ≤ ‖P.adjoint y‖ * ‖y‖ := by simpa [norm_pow] using hs
  by_cases hz : y = 0
  · simp [hz]
  · have hp : 0 < ‖y‖ := norm_pos_iff.mpr hz
    nlinarith

theorem projector_adjoint_lower_bound_on_range (P : F →L[ℂ] F) (hP : P.comp P = P)
    (y : F) (hy : y ∈ P.range) : ‖y‖ ≤ ‖P.adjoint y‖ :=
  adjoint_lower_bound_of_fixed_point P y (projector_apply_eq_self_on_range P hP y hy)

@[expose] noncomputable def projectorRangeIsometry [FiniteDimensional ℂ F]
    (P : F →L[ℂ] F) : EuclideanSpace ℂ (Fin (Module.finrank ℂ P.range)) →ₗᵢ[ℂ] F where
  toLinearMap := P.range.subtype.comp (stdOrthonormalBasis ℂ P.range).repr.symm.toLinearMap
  norm_map' := by
    intro x
    exact (stdOrthonormalBasis ℂ P.range).repr.symm.norm_map x

theorem projectorRangeIsometry_mem [FiniteDimensional ℂ F] (P : F →L[ℂ] F)
    (q : EuclideanSpace ℂ (Fin (Module.finrank ℂ P.range))) :
    projectorRangeIsometry P q ∈ P.range := by
  change (((stdOrthonormalBasis ℂ P.range).repr.symm q : P.range) : F) ∈ P.range
  exact ((stdOrthonormalBasis ℂ P.range).repr.symm q).property

theorem projectorRangeIsometry_range [FiniteDimensional ℂ F] (P : F →L[ℂ] F) :
    Set.range (projectorRangeIsometry P) = (P.range : Set F) := by
  ext y
  constructor
  · rintro ⟨q, rfl⟩
    exact projectorRangeIsometry_mem P q
  · intro hy
    refine ⟨(stdOrthonormalBasis ℂ P.range).repr ⟨y, hy⟩, ?_⟩
    change (((stdOrthonormalBasis ℂ P.range).repr.symm
      ((stdOrthonormalBasis ℂ P.range).repr ⟨y, hy⟩) : P.range) : F) = y
    simp

theorem projectorRangeIsometry_adjoint_lower [FiniteDimensional ℂ F]
    (P : F →L[ℂ] F) (hP : P.comp P = P)
    (q : EuclideanSpace ℂ (Fin (Module.finrank ℂ P.range))) :
    ‖q‖ ≤ ‖P.adjoint (projectorRangeIsometry P q)‖ := by
  have h := projector_adjoint_lower_bound_on_range P hP (projectorRangeIsometry P q)
    (projectorRangeIsometry_mem P q)
  simpa only [LinearIsometry.norm_map] using h

end SchurFormal
