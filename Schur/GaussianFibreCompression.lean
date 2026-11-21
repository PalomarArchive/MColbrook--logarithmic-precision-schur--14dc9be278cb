module

public import Schur.GaussianFibreGeometry

/-! Explicit affine compression on a fixed two-row fibre, and the sharp
Frobenius consequence of a two-target inverse conorm event. -/

public section
namespace SchurFormal.Gaussian
set_option backward.isDefEq.respectTransparency false

theorem exists_common_kernel_frame {n : ℕ}
    (B : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (U : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (hcompletion : ∃ R : EuclideanSpace ℂ (Fin n) →L[ℂ] DetectorSpace,
      ∃ M : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n),
        ∀ x, M x = B x + U (R x)) :
    ∃ Q : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      ∃ D0 : DetectorSpace →L[ℂ] DetectorSpace,
        ∀ v, B (Q v) = U (D0 v) := by
  obtain ⟨R0, M0, hM0⟩ := hcompletion
  let F := M0.symm.toContinuousLinearMap.comp U.toContinuousLinearMap
  have hF : Function.Injective F := M0.symm.injective.comp U.injective
  obtain ⟨Q, C, hfac⟩ := exists_isometry_factor F hF
  have hbase (v : DetectorSpace) : M0 (Q v) = U (C.symm v) := by
    have h := hfac (C.symm v)
    change M0.symm (U (C.symm v)) = Q (C (C.symm v)) at h
    rw [C.apply_symm_apply] at h
    rw [← h, M0.apply_symm_apply]
  refine ⟨Q, C.symm.toContinuousLinearMap - R0.comp Q.toContinuousLinearMap, ?_⟩
  intro v
  change B (Q v) = U (C.symm v - R0 (Q v))
  rw [map_sub]
  have h0 := hM0 (Q v)
  have hb := hbase v
  rw [h0] at hb
  rw [← hb]
  abel

theorem affine_two_row_compression {n : ℕ}
    (B : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (U Q : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (D0 : DetectorSpace →L[ℂ] DetectorSpace)
    (hbase : ∀ v, B (Q v) = U (D0 v))
    (R : EuclideanSpace ℂ (Fin n) →L[ℂ] DetectorSpace) (v : DetectorSpace) :
    (B + U.toContinuousLinearMap.comp R) (Q v) =
      U ((D0 + R.comp Q.toContinuousLinearMap) v) := by
  change B (Q v) + U (R (Q v)) = U (D0 v + R (Q v))
  rw [map_add, hbase]

theorem inverse_conorm_compression_bound {n : ℕ}
    (M : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (U Q : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (C D : DetectorSpace ≃L[ℂ] DetectorSpace)
    (hinv : ∀ v, M.symm (U v) = Q (D.symm v))
    (eps : ℝ)
    (hconorm : ∀ v, Real.sqrt 2 * ‖v‖ ≤ eps * ‖M.symm (U (C v))‖)
    (w : DetectorSpace) :
    Real.sqrt 2 * ‖C.symm (D w)‖ ≤ eps * ‖w‖ := by
  have h := hconorm (C.symm (D w))
  rw [C.apply_symm_apply, hinv, D.symm_apply_apply, Q.norm_map] at h
  exact h

theorem inverse_conorm_compression_column_sum {n : ℕ}
    (M : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (U Q : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (C D : DetectorSpace ≃L[ℂ] DetectorSpace)
    (hinv : ∀ v, M.symm (U v) = Q (D.symm v))
    (eps : ℝ) (heps : 0 ≤ eps)
    (hconorm : ∀ v, Real.sqrt 2 * ‖v‖ ≤ eps * ‖M.symm (U (C v))‖) :
    (∑ j : Fin 2, ‖C.symm (D (EuclideanSpace.single j 1))‖ ^ 2) ≤ eps ^ 2 := by
  have hbound (j : Fin 2) :
      2 * ‖C.symm (D (EuclideanSpace.single j 1))‖ ^ 2 ≤ eps ^ 2 := by
    have h := inverse_conorm_compression_bound M U Q C D hinv eps hconorm
      (EuclideanSpace.single j 1)
    simp only [PiLp.norm_single, norm_one, mul_one] at h
    have hs := (sq_le_sq₀ (by positivity) heps).mpr h
    rwa [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hs
  rw [Fin.sum_univ_two]
  linarith [hbound 0, hbound 1]

#print axioms exists_common_kernel_frame
#print axioms affine_two_row_compression
#print axioms inverse_conorm_compression_bound
#print axioms inverse_conorm_compression_column_sum
end SchurFormal.Gaussian
