module

public import Schur.GaussianFibreGeometry
public import Schur.MatrixCompression

/-! Exact coordinate inclusions and an orthonormal frame for an invariant
subspace. The frame bound retains the original full-basis condition factor. -/

public section
namespace SchurFormal.Gaussian
open SchurFormal.MatrixCompression SchurFormal.EigenvectorConstruction
set_option backward.isDefEq.respectTransparency false

theorem coordinateRestriction_comp_adjoint {m n : ℕ} (idx : Fin m ↪ Fin n) :
    (coordinateRestriction idx).comp (coordinateRestriction idx).adjoint = 1 := by
  ext x i
  change coordinateRestriction idx ((coordinateRestriction idx).adjoint x) i = x i
  simp only [coordinateRestriction_adjoint_apply, map_sum, map_smul,
    euclidean_sum_apply, PiLp.smul_apply, coordinateRestriction_apply, coordinateVector]
  simp [idx.injective.eq_iff]

@[expose] noncomputable def coordinateInclusionIsometry {m n : ℕ}
    (idx : Fin m ↪ Fin n) :
    EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) where
  toLinearMap := (coordinateRestriction idx).adjoint.toLinearMap
  norm_map' x := by
    change ‖(coordinateRestriction idx).adjoint x‖ = ‖x‖
    have hR := coordinateRestriction_norm_le_one idx
    have hRa : ‖(coordinateRestriction idx).adjoint‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact hR
    apply le_antisymm
    · calc
        _ ≤ ‖(coordinateRestriction idx).adjoint‖ * ‖x‖ :=
          (coordinateRestriction idx).adjoint.le_opNorm x
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right hRa (norm_nonneg _)
        _ = _ := one_mul _
    · have hid : coordinateRestriction idx ((coordinateRestriction idx).adjoint x) = x :=
        congrArg (fun F : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) => F x)
          (coordinateRestriction_comp_adjoint idx)
      calc
        _ = ‖coordinateRestriction idx ((coordinateRestriction idx).adjoint x)‖ :=
          congrArg norm hid.symm
        _ ≤ ‖coordinateRestriction idx‖ * ‖(coordinateRestriction idx).adjoint x‖ :=
          (coordinateRestriction idx).le_opNorm _
        _ ≤ 1 * ‖(coordinateRestriction idx).adjoint x‖ :=
          mul_le_mul_of_nonneg_right hR (norm_nonneg _)
        _ = _ := one_mul _

theorem coordinateInclusionIsometry_coordinate {m n : ℕ}
    (idx : Fin m ↪ Fin n) (j : Fin m) :
    coordinateInclusionIsometry idx (coordinateVector j) = coordinateVector (idx j) :=
  coordinateRestriction_adjoint_coordinate idx j

theorem coordinateInclusionIsometry_adjoint {m n : ℕ}
    (idx : Fin m ↪ Fin n) :
    (coordinateInclusionIsometry idx).toContinuousLinearMap.adjoint =
      coordinateRestriction idx := by
  change (coordinateRestriction idx).adjoint.adjoint = coordinateRestriction idx
  rw [ContinuousLinearMap.adjoint_adjoint]

theorem exists_conditioned_invariant_frame {k n : ℕ}
    (L : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (S : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (A : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (D : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin k))
    (hrel : ∀ v, A (L (S v)) = L (S (D v))) :
    ∃ U : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      ‖A.comp U.toContinuousLinearMap‖ ≤
        ‖L.toContinuousLinearMap‖ * ‖D‖ * ‖L.symm.toContinuousLinearMap‖ := by
  let F := L.toContinuousLinearMap.comp S.toContinuousLinearMap
  have hF : Function.Injective F := L.injective.comp S.injective
  obtain ⟨U, C, hfac⟩ := exists_isometry_factor F hF
  have hf (v : EuclideanSpace ℂ (Fin k)) : L (S (C.symm v)) = U v := by
    have h := hfac (C.symm v)
    change L (S (C.symm v)) = U (C (C.symm v)) at h
    rwa [C.apply_symm_apply] at h
  have hpre (v : EuclideanSpace ℂ (Fin k)) :
      ‖C.symm v‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖v‖ := by
    have hid : S (C.symm v) = L.symm (U v) := by
      apply L.injective
      rw [hf, L.apply_symm_apply]
    calc
      _ = ‖S (C.symm v)‖ := (S.norm_map _).symm
      _ = ‖L.symm (U v)‖ := congrArg norm hid
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖U v‖ := L.symm.toContinuousLinearMap.le_opNorm _
      _ = _ := by rw [U.norm_map]
  refine ⟨U, ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change ‖A (U v)‖ ≤ _
  rw [← hf v, hrel]
  calc
    _ ≤ ‖L.toContinuousLinearMap‖ * ‖S (D (C.symm v))‖ :=
      L.toContinuousLinearMap.le_opNorm _
    _ = ‖L.toContinuousLinearMap‖ * ‖D (C.symm v)‖ := by rw [S.norm_map]
    _ ≤ ‖L.toContinuousLinearMap‖ * (‖D‖ * ‖C.symm v‖) :=
      mul_le_mul_of_nonneg_left (D.le_opNorm _) (norm_nonneg _)
    _ ≤ ‖L.toContinuousLinearMap‖ *
        (‖D‖ * (‖L.symm.toContinuousLinearMap‖ * ‖v‖)) := by
      gcongr
      exact hpre v
    _ = _ := by ring

#print axioms coordinateRestriction_comp_adjoint
#print axioms coordinateInclusionIsometry_coordinate
#print axioms coordinateInclusionIsometry_adjoint
#print axioms exists_conditioned_invariant_frame
end SchurFormal.Gaussian
