module

public import Schur.GaussianTargetDetection

/-! Rank-free exact two-row fibre geometry. An orthonormal frame is chosen from
one invertible completion and then works for every invertible completion in
that same two-row affine fibre. -/

public section
namespace SchurFormal.Gaussian
set_option backward.isDefEq.respectTransparency false

theorem exists_isometry_factor {k n : ℕ}
    (F : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (hF : Function.Injective F) :
    ∃ U : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      ∃ C : EuclideanSpace ℂ (Fin k) ≃L[ℂ] EuclideanSpace ℂ (Fin k),
        ∀ x, F x = U (C x) := by
  classical
  let e := LinearEquiv.ofInjective F.toLinearMap hF
  have hd : Module.finrank ℂ F.toLinearMap.range = k := by
    rw [← e.finrank_eq]
    simp
  let b : OrthonormalBasis (Fin k) ℂ F.toLinearMap.range :=
    (stdOrthonormalBasis ℂ F.toLinearMap.range).reindex (finCongr hd)
  let U := F.toLinearMap.range.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let C := (e.trans b.repr.toLinearEquiv).toContinuousLinearEquiv
  refine ⟨U, C, ?_⟩
  intro x
  change F x = ↑(b.repr.symm (b.repr (e x)))
  rw [b.repr.symm_apply_apply]
  rfl

theorem compression_injective_of_invertible {n : ℕ}
    (M : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (U Q : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (D : DetectorSpace →L[ℂ] DetectorSpace)
    (hrel : ∀ v, M (Q v) = U (D v)) : Function.Injective D := by
  intro x y hxy
  apply Q.injective
  apply M.injective
  rw [hrel, hrel, hxy]

theorem exists_inverse_compression_equiv {n : ℕ}
    (M : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (U Q : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (D : DetectorSpace →L[ℂ] DetectorSpace)
    (hrel : ∀ v, M (Q v) = U (D v)) :
    ∃ De : DetectorSpace ≃L[ℂ] DetectorSpace,
      (∀ v, De v = D v) ∧ ∀ v, M.symm (U v) = Q (De.symm v) := by
  have hi := compression_injective_of_invertible M U Q D hrel
  have hs : Function.Surjective D := LinearMap.injective_iff_surjective.mp hi
  let De := (LinearEquiv.ofBijective D.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv
  refine ⟨De, fun _ => rfl, ?_⟩
  intro v
  apply M.injective
  rw [M.apply_symm_apply, hrel]
  change U v = U (De (De.symm v))
  rw [De.apply_symm_apply]

theorem exists_fixed_two_row_frame {n : ℕ}
    (B : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (U : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (hcompletion : ∃ R : EuclideanSpace ℂ (Fin n) →L[ℂ] DetectorSpace,
      ∃ M : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n),
        ∀ x, M x = B x + U (R x)) :
    ∃ Q : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      ∀ (R : EuclideanSpace ℂ (Fin n) →L[ℂ] DetectorSpace)
        (M : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n)),
        (∀ x, M x = B x + U (R x)) →
          ∃ D : DetectorSpace ≃L[ℂ] DetectorSpace,
            ∀ v, M.symm (U v) = Q (D.symm v) := by
  obtain ⟨R0, M0, hM0⟩ := hcompletion
  let F := M0.symm.toContinuousLinearMap.comp U.toContinuousLinearMap
  have hF : Function.Injective F := M0.symm.injective.comp U.injective
  obtain ⟨Q, C, hfac⟩ := exists_isometry_factor F hF
  have hbase (v : DetectorSpace) : M0 (Q v) = U (C.symm v) := by
    have h := hfac (C.symm v)
    change M0.symm (U (C.symm v)) = Q (C (C.symm v)) at h
    rw [C.apply_symm_apply] at h
    rw [← h, M0.apply_symm_apply]
  refine ⟨Q, ?_⟩
  intro R M hM
  let D := C.symm.toContinuousLinearMap + (R - R0).comp Q.toContinuousLinearMap
  have hrel (v : DetectorSpace) : M (Q v) = U (D v) := by
    have h0 := hM0 (Q v)
    have hb := hbase v
    rw [hM]
    change B (Q v) + U (R (Q v)) =
      U (C.symm v + (R (Q v) - R0 (Q v)))
    rw [map_add, map_sub]
    rw [h0] at hb
    rw [← hb]
    abel
  obtain ⟨De, hDe, hinv⟩ := exists_inverse_compression_equiv M U Q D hrel
  exact ⟨De, hinv⟩

#print axioms exists_isometry_factor
#print axioms compression_injective_of_invertible
#print axioms exists_inverse_compression_equiv
#print axioms exists_fixed_two_row_frame
end SchurFormal.Gaussian
