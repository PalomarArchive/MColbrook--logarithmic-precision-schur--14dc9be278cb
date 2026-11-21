module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith

/-! Equal-dimensional subspaces convert a one-sided range angle into a
two-sided projector estimate. No reverse-angle premise is assumed. -/

public section

namespace SchurFormal.SubspaceGap

set_option backward.isDefEq.respectTransparency false

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [FiniteDimensional ℂ H]

theorem projection_lower_bound (U V : Submodule ℂ H) (theta : ℝ)
    (hgap : ∀ x ∈ V, ‖Uᗮ.starProjection x‖ ≤ theta * ‖x‖) (x : H) (hx : x ∈ V) :
    (1 - theta) * ‖x‖ ≤ ‖U.starProjection x‖ := by
  have ht := norm_add_le (U.starProjection x) (Uᗮ.starProjection x)
  rw [U.starProjection_add_starProjection_orthogonal x] at ht
  have hg := hgap x hx
  linarith

theorem restricted_projection_injective (U V : Submodule ℂ H) (theta : ℝ)
    (htheta : theta < 1)
    (hgap : ∀ x ∈ V, ‖Uᗮ.starProjection x‖ ≤ theta * ‖x‖) :
    Function.Injective (U.orthogonalProjectionOnto.toLinearMap.comp V.subtype) := by
  intro x y hxy
  have hp : U.starProjection (x : H) = U.starProjection (y : H) := congrArg Subtype.val hxy
  have hz : U.starProjection ((x : H) - (y : H)) = 0 := by rw [map_sub, hp, sub_self]
  have hb := projection_lower_bound U V theta hgap ((x : H) - (y : H)) (V.sub_mem x.property y.property)
  rw [hz, norm_zero] at hb
  have hn : ‖(x : H) - (y : H)‖ = 0 := by nlinarith [norm_nonneg ((x : H) - (y : H))]
  exact Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hn))

theorem equal_dimensional_reverse_gap (U V : Submodule ℂ H)
    (hdim : Module.finrank ℂ U = Module.finrank ℂ V) (theta : ℝ)
    (htheta0 : 0 ≤ theta) (htheta : theta < 1)
    (hgap : ∀ x ∈ V, ‖Uᗮ.starProjection x‖ ≤ theta * ‖x‖) :
    ∀ x ∈ U, ‖Vᗮ.starProjection x‖ ≤ (theta / (1 - theta)) * ‖x‖ := by
  let f := U.orthogonalProjectionOnto.toLinearMap.comp V.subtype
  have hf : Function.Surjective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim.symm).mp
      (restricted_projection_injective U V theta htheta hgap)
  intro x hx
  obtain ⟨v, hv⟩ := hf (⟨x, hx⟩ : U)
  have hp : U.starProjection (v : H) = x := congrArg Subtype.val hv
  have hvn : ‖(v : H)‖ ≤ ‖x‖ / (1 - theta) := by
    apply (le_div_iff₀ (sub_pos.mpr htheta)).mpr
    have hb := projection_lower_bound U V theta hgap (v : H) v.property
    rw [hp] at hb
    nlinarith
  have hvzero : Vᗮ.starProjection (v : H) = 0 := by
    rw [V.starProjection_orthogonal_val, V.starProjection_eq_self_iff.mpr v.property, sub_self]
  have hdiff : Vᗮ.starProjection x = Vᗮ.starProjection (x - (v : H)) := by
    rw [map_sub, hvzero, sub_zero]
  have hdist : ‖x - (v : H)‖ = ‖Uᗮ.starProjection (v : H)‖ := by
    rw [U.starProjection_orthogonal_val, hp, norm_sub_rev]
  calc
    _ = ‖Vᗮ.starProjection (x - (v : H))‖ := congrArg norm hdiff
    _ ≤ ‖x - (v : H)‖ := Vᗮ.norm_starProjection_apply_le _
    _ = ‖Uᗮ.starProjection (v : H)‖ := hdist
    _ ≤ theta * ‖(v : H)‖ := hgap _ v.property
    _ ≤ theta * (‖x‖ / (1 - theta)) := mul_le_mul_of_nonneg_left hvn htheta0
    _ = _ := by ring

theorem off_projection_norm_bound (U V : Submodule ℂ H) (theta : ℝ)
    (htheta : 0 ≤ theta)
    (hgap : ∀ x ∈ V, ‖Uᗮ.starProjection x‖ ≤ theta * ‖x‖) :
    ‖Uᗮ.starProjection.comp V.starProjection‖ ≤ theta := by
  apply ContinuousLinearMap.opNorm_le_bound _ htheta
  intro x
  exact (hgap _ (V.starProjection_apply_mem x)).trans
    (mul_le_mul_of_nonneg_left (V.norm_starProjection_apply_le x) htheta)

theorem equal_dimensional_projection_gap (U V : Submodule ℂ H)
    (hdim : Module.finrank ℂ U = Module.finrank ℂ V) (theta : ℝ)
    (htheta0 : 0 ≤ theta) (htheta : theta < 1)
    (hgap : ∀ x ∈ V, ‖Uᗮ.starProjection x‖ ≤ theta * ‖x‖) :
    ‖U.starProjection - V.starProjection‖ ≤ theta + theta / (1 - theta) := by
  letI : CompleteSpace H := FiniteDimensional.complete ℂ H
  have hforward := off_projection_norm_bound U V theta htheta0 hgap
  have hreverse := off_projection_norm_bound V U (theta / (1 - theta))
    (div_nonneg htheta0 (sub_pos.mpr htheta).le)
    (equal_dimensional_reverse_gap U V hdim theta htheta0 htheta hgap)
  have hUs : U.starProjection.adjoint = U.starProjection := isSelfAdjoint_starProjection U
  have hVs : Vᗮ.starProjection.adjoint = Vᗮ.starProjection := isSelfAdjoint_starProjection Vᗮ
  have hadj : ‖U.starProjection.comp Vᗮ.starProjection‖ ≤ theta / (1 - theta) := by
    rw [← ContinuousLinearMap.adjoint.norm_map (U.starProjection.comp Vᗮ.starProjection),
      ContinuousLinearMap.adjoint_comp, hUs, hVs]
    exact hreverse
  have heq : U.starProjection - V.starProjection =
      U.starProjection.comp Vᗮ.starProjection - Uᗮ.starProjection.comp V.starProjection := by
    ext x
    simp only [sub_apply, ContinuousLinearMap.comp_apply,
      U.starProjection_orthogonal_val, V.starProjection_orthogonal_val, map_sub]
    abel
  rw [heq]
  exact (norm_sub_le _ _).trans (by linarith)

end SchurFormal.SubspaceGap
