module

public import Schur.GaussianGramDeterminant
public import Schur.GaussianFibreEllipsoid
public import Schur.MatrixCompression

/-! The fixed-target coordinates retain exactly the literal Gram determinant
factor required by the actual Gaussian target moment. -/

public section
namespace SchurFormal.Gaussian
open SchurFormal.MatrixCompression
set_option backward.isDefEq.respectTransparency false

theorem twoColumnGram_isometry {m n : ℕ}
    (U : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (cols : Fin 2 → EuclideanSpace ℂ (Fin m)) :
    twoColumnGram (fun j => U (cols j)) = twoColumnGram cols := by
  ext i j
  exact U.inner_map_map _ _

theorem twoColumnGram_detectorMatrix (F : DetectorSpace →L[ℂ] DetectorSpace) :
    twoColumnGram (fun j => F (EuclideanSpace.single j 1)) =
      (detectorMatrix F).conjTranspose * detectorMatrix F := by
  ext i j
  change inner ℂ (F (EuclideanSpace.single i 1)) (F (EuclideanSpace.single j 1)) =
    ∑ k : Fin 2, star (detectorMatrix F k i) * detectorMatrix F k j
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rw [RCLike.inner_apply, ← detectorMatrix_column, ← detectorMatrix_column]
  exact mul_comm _ _

theorem targetFactor_gram_det_norm {n : ℕ}
    (U : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (C : DetectorSpace ≃L[ℂ] DetectorSpace) :
    ‖(twoColumnGram (fun j => U (C (EuclideanSpace.single j 1)))).det‖ ^ 2 =
      ‖(detectorMatrix C.toContinuousLinearMap).det‖ ^ 4 := by
  rw [twoColumnGram_isometry]
  change ‖(twoColumnGram (fun j => C.toContinuousLinearMap (EuclideanSpace.single j 1))).det‖ ^ 2 = _
  rw [twoColumnGram_detectorMatrix, Matrix.det_mul, Matrix.det_conjTranspose, norm_mul, norm_star]
  ring

@[expose] noncomputable def twoTargetCLM {n : ℕ}
    (cols : Fin 2 → EuclideanSpace ℂ (Fin n)) :
    DetectorSpace →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin (m := Fin n) (n := Fin 2) (𝕜 := ℂ)
      (fun i j => (cols j).ofLp i))

theorem twoTargetCLM_apply {n : ℕ}
    (cols : Fin 2 → EuclideanSpace ℂ (Fin n)) (v : DetectorSpace) :
    twoTargetCLM cols v = twoTargetImage cols v := by
  apply WithLp.ofLp_injective
  funext i
  change (∑ j : Fin 2, (cols j).ofLp i * v.ofLp j) =
    (∑ j : Fin 2, v.ofLp j • cols j).ofLp i
  rw [euclidean_sum_apply]
  simp only [PiLp.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  exact mul_comm _ _

theorem twoTargetCLM_basis {n : ℕ}
    (cols : Fin 2 → EuclideanSpace ℂ (Fin n)) (j : Fin 2) :
    twoTargetCLM cols (EuclideanSpace.single j 1) = cols j := by
  rw [twoTargetCLM_apply]
  fin_cases j <;> simp [twoTargetImage]

theorem exists_target_isometry_factor {n : ℕ}
    (cols : Fin 2 → EuclideanSpace ℂ (Fin n))
    (hi : Function.Injective (twoTargetCLM cols)) :
    ∃ U : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      ∃ C : DetectorSpace ≃L[ℂ] DetectorSpace,
        (∀ v, twoTargetImage cols v = U (C v)) ∧
        ‖(twoColumnGram cols).det‖ ^ 2 =
          ‖(detectorMatrix C.toContinuousLinearMap).det‖ ^ 4 := by
  obtain ⟨U, C, hfac⟩ := exists_isometry_factor (twoTargetCLM cols) hi
  have hcols : cols = fun j => U (C (EuclideanSpace.single j 1)) := by
    funext j
    have h := hfac (EuclideanSpace.single j 1)
    rwa [twoTargetCLM_basis] at h
  refine ⟨U, C, ?_, ?_⟩
  · intro v
    rw [← twoTargetCLM_apply]
    exact hfac v
  · rw [hcols]
    exact targetFactor_gram_det_norm U C

#print axioms twoColumnGram_isometry
#print axioms twoColumnGram_detectorMatrix
#print axioms targetFactor_gram_det_norm
#print axioms twoTargetCLM_apply
#print axioms twoTargetCLM_basis
#print axioms exists_target_isometry_factor
end SchurFormal.Gaussian
