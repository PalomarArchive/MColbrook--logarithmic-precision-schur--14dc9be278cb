module

public import Schur.GaussianTwoRows

/-! Sharp actual two-free-row inverse-target probability. All row laws,
conditional compression, invertibility and ellipsoid containment are derived.
The bad set is bounded using outer measure, without a measurable inverse choice. -/

public section
namespace SchurFormal.Gaussian
open MeasureTheory
open scoped NNReal
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def twoRowInverseTargetEvent {n : ℕ}
    (B : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (U : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (C : DetectorSpace ≃L[ℂ] DetectorSpace) (sigma eps : ℝ) :
    Set (Fin 2 → EuclideanSpace ℂ (Fin n)) :=
  {rows | ∃ M : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n),
    (∀ x, M x = B x + U ((sigma : ℂ) • twoRowsCLM rows x)) ∧
      ∀ v, Real.sqrt 2 * ‖v‖ ≤ eps * ‖M.symm (U (C v))‖}

theorem measurable_twoRowCompression_pack {n : ℕ}
    (D0 : DetectorSpace →L[ℂ] DetectorSpace)
    (Q : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (sigma : ℝ) :
    Measurable (fun rows : Fin 2 → EuclideanSpace ℂ (Fin n) =>
      twoMatrixPack (detectorMatrix (twoRowCompression D0 Q sigma rows))) := by
  have heq :
      (fun rows : Fin 2 → EuclideanSpace ℂ (Fin n) =>
        twoMatrixPack (detectorMatrix (twoRowCompression D0 Q sigma rows))) =
      (fun rows => twoMatrixPack (detectorMatrix D0) + (sigma : ℂ) •
        packTwoColumns (fun i => gaussianRowProjection Q (rows i))) := by
    funext rows
    exact twoRowCompression_pack D0 Q sigma rows
  rw [heq]
  unfold packTwoColumns
  fun_prop

theorem twoRowCompletion_compression {n : ℕ}
    (B : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (U Q : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (D0 : DetectorSpace →L[ℂ] DetectorSpace)
    (hbase : ∀ v, B (Q v) = U (D0 v))
    (sigma : ℝ) (rows : Fin 2 → EuclideanSpace ℂ (Fin n))
    (M : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n))
    (hM : ∀ x, M x = B x + U ((sigma : ℂ) • twoRowsCLM rows x))
    (v : DetectorSpace) :
    M (Q v) = U (twoRowCompression D0 Q sigma rows v) := by
  rw [hM]
  change B (Q v) + U ((sigma : ℂ) • twoRowsCLM rows (Q v)) =
    U (D0 v + (sigma : ℂ) • twoRowsCLM rows (Q v))
  rw [map_add, hbase]

theorem properGaussian_twoRow_inverse_target_tail {n : ℕ}
    (B : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (U : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (C : DetectorSpace ≃L[ℂ] DetectorSpace)
    (sigma eps : ℝ) (hsigma : sigma ≠ 0) (heps : 0 ≤ eps) :
    (Measure.pi (fun _ : Fin 2 => properVectorGaussian n))
      (twoRowInverseTargetEvent B U C sigma eps) ≤
      ENNReal.ofReal (eps ^ 8 * ‖(detectorMatrix C.toContinuousLinearMap).det‖ ^ 4 /
        (24 * sigma ^ 8)) := by
  classical
  by_cases hc : ∃ R : EuclideanSpace ℂ (Fin n) →L[ℂ] DetectorSpace,
      ∃ M : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n),
        ∀ x, M x = B x + U (R x)
  · obtain ⟨Q, D0, hbase⟩ := exists_common_kernel_frame B U hc
    let f := fun rows : Fin 2 → EuclideanSpace ℂ (Fin n) =>
      twoMatrixPack (detectorMatrix (twoRowCompression D0 Q sigma rows))
    let E : Set GaussianFourSpace :=
      fourLeftMap (detectorMatrix C.toContinuousLinearMap) ''
        Metric.closedBall 0 eps
    have hE : MeasurableSet E := by
      have hk : IsCompact E := (isCompact_closedBall (0 : GaussianFourSpace) eps).image
        (fourLeftMap (detectorMatrix C.toContinuousLinearMap)).continuous_of_finiteDimensional
      exact hk.isClosed.measurableSet
    have hf : Measurable f := measurable_twoRowCompression_pack D0 Q sigma
    have hsub : twoRowInverseTargetEvent B U C sigma eps ⊆ f ⁻¹' E := by
      intro rows hrows
      obtain ⟨M, hM, hconorm⟩ := hrows
      have hrel := twoRowCompletion_compression B U Q D0 hbase sigma rows M hM
      obtain ⟨De, hDe, hinv⟩ := exists_inverse_compression_equiv M U Q
        (twoRowCompression D0 Q sigma rows) hrel
      have heq : De.toContinuousLinearMap = twoRowCompression D0 Q sigma rows := by
        apply ContinuousLinearMap.ext
        exact hDe
      have himage := inverse_conorm_two_matrix_image M U Q C De hinv eps heps hconorm
      change twoMatrixPack (detectorMatrix (twoRowCompression D0 Q sigma rows)) ∈ E
      simpa only [heq] using himage
    have hv : NNReal.mk (sigma ^ 2) (sq_nonneg sigma) ≠ 0 := by
      intro h
      have h' := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
      change sigma ^ 2 = 0 at h'
      exact (pow_ne_zero 2 hsigma) h'
    calc
      _ ≤ (Measure.pi (fun _ : Fin 2 => properVectorGaussian n)) (f ⁻¹' E) :=
        measure_mono hsub
      _ = ((Measure.pi (fun _ : Fin 2 => properVectorGaussian n)).map f) E :=
        (Measure.map_apply hf hE).symm
      _ = (fourGaussian (fourMeanCoordinates (twoMatrixPack (detectorMatrix D0)))
          (NNReal.mk (sigma ^ 2) (sq_nonneg sigma))) E := by
        rw [properGaussian_twoRowCompression_law]
      _ ≤ ENNReal.ofReal (eps ^ 8 *
          ‖(detectorMatrix C.toContinuousLinearMap).det‖ ^ 4 /
          (24 * ((NNReal.mk (sigma ^ 2) (sq_nonneg sigma) : ℝ≥0) : ℝ) ^ 4)) :=
        fourGaussian_left_image_closedBall_le _ _ hv _ 0 eps heps
      _ = _ := by
        congr 1
        rw [NNReal.coe_mk, ← pow_mul]
  · have hempty : twoRowInverseTargetEvent B U C sigma eps = ∅ := by
      ext rows
      constructor
      · rintro ⟨M, hM, hconorm⟩
        apply False.elim
        apply hc
        refine ⟨(sigma : ℂ) • twoRowsCLM rows, M, ?_⟩
        intro x
        exact hM x
      · intro h
        exact False.elim h
    rw [hempty, measure_empty]
    exact zero_le

#print axioms measurable_twoRowCompression_pack
#print axioms twoRowCompletion_compression
#print axioms properGaussian_twoRow_inverse_target_tail
end SchurFormal.Gaussian
