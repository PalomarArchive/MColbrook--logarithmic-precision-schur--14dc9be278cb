module

public import Schur.GaussianCoordinateTail
public import Schur.GaussianTargetGram
public import Schur.GaussianLeftAction
public import Schur.GaussianInverseWitness

/-! Sharp inverse-target probability for every fixed target array. Target
rotation, all remaining Gaussian rows and rank-deficient targets are covered. -/

public section
namespace SchurFormal.Gaussian
open MeasureTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

theorem inverseTarget_target_injective {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (eps : ℝ)
    (cols : Fin 2 → EuclideanSpace ℂ (Fin n))
    (hcols : cols ∈ inverseTargetEvent M eps) : Function.Injective (twoTargetCLM cols) := by
  intro x y hxy
  by_contra hne
  have hz : twoTargetImage cols (x - y) = 0 := by
    rw [← twoTargetCLM_apply, map_sub, hxy, sub_self]
  have h := hcols (x - y)
  rw [hz, map_zero, norm_zero, mul_zero] at h
  have hp : 0 < Real.sqrt 2 * ‖x - y‖ :=
    mul_pos (Real.sqrt_pos.mpr (by norm_num)) (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  exact (not_le_of_gt hp) h

theorem inverseTarget_leftRows_transport {m : ℕ}
    (A : Matrix (Fin (2 + m)) (Fin (2 + m)) ℂ) (sigma eps : ℝ)
    (cols : Fin 2 → EuclideanSpace ℂ (Fin (2 + m)))
    (U : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 + m)))
    (C : DetectorSpace ≃L[ℂ] DetectorSpace)
    (hfactor : ∀ v, twoTargetImage cols v = U (C v))
    (W : EuclideanSpace ℂ (Fin (2 + m)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 + m)))
    (hWU : ∀ v, W (U v) = coordinateInclusionIsometry (firstTwoEmbedding m) v)
    (rows : Fin (2 + m) → EuclideanSpace ℂ (Fin (2 + m)))
    (hrows : cols ∈ inverseTargetEvent (matrixFromRows A sigma rows) eps) :
    coordinateTargetColumns m C ∈ inverseTargetEvent
      (matrixFromRows (leftMeanMatrix W A) sigma (leftRows W rows)) eps := by
  obtain ⟨E, hE, hconorm⟩ := inverseTargetEvent_witness
    (matrixFromRows A sigma rows) eps cols hrows
  let F := E.trans W.toContinuousLinearEquiv
  have hF : F.toContinuousLinearMap =
      Matrix.toEuclideanCLM (n := Fin (2 + m)) (𝕜 := ℂ)
        (matrixFromRows (leftMeanMatrix W A) sigma (leftRows W rows)) := by
    apply ContinuousLinearMap.ext
    intro x
    change W (E.toContinuousLinearMap x) = _
    rw [hE]
    exact (leftRows_affine_operator W A sigma rows x).symm
  have hinv := matrixInverseOperator_of_equiv
    (matrixFromRows (leftMeanMatrix W A) sigma (leftRows W rows)) F hF
  intro v
  change Real.sqrt 2 * ‖v‖ ≤ eps *
    ‖Matrix.toEuclideanCLM (n := Fin (2 + m)) (𝕜 := ℂ)
      (matrixFromRows (leftMeanMatrix W A) sigma (leftRows W rows))⁻¹
        (twoTargetImage (coordinateTargetColumns m C) v)‖
  rw [hinv]
  change Real.sqrt 2 * ‖v‖ ≤ eps *
    ‖E.symm (W.symm (twoTargetImage (coordinateTargetColumns m C) v))‖
  have ht : twoTargetImage (coordinateTargetColumns m C) v = W (twoTargetImage cols v) := by
    rw [twoTargetImage_coordinateTargetColumns, hfactor, hWU]
  rw [ht, W.symm_apply_apply]
  exact hconorm v

theorem properGaussian_fixed_target_tail_of_injective {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ)
    (cols : Fin 2 → EuclideanSpace ℂ (Fin n))
    (hi : Function.Injective (twoTargetCLM cols))
    (sigma eps : ℝ) (hsigma : sigma ≠ 0) (heps : 0 ≤ eps) :
    (Measure.pi (fun _ : Fin n => properVectorGaussian n))
      {rows | cols ∈ inverseTargetEvent (matrixFromRows A sigma rows) eps} ≤
      ENNReal.ofReal (eps ^ 8 * ‖(twoColumnGram cols).det‖ ^ 2 / (24 * sigma ^ 8)) := by
  classical
  have hn : 2 ≤ n := by
    calc
      2 = Module.finrank ℂ (twoTargetCLM cols).toLinearMap.range := by
        simpa using (LinearEquiv.ofInjective (twoTargetCLM cols).toLinearMap hi).finrank_eq
      _ ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin n)) :=
        (twoTargetCLM cols).toLinearMap.range.finrank_le
      _ = n := by simp
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨U, C, hfactor, hGram⟩ := exists_target_isometry_factor cols hi
  obtain ⟨W, hWU⟩ := exists_unitary_coordinate_alignment (firstTwoEmbedding m) U
  let S : Set (Fin (2 + m) → EuclideanSpace ℂ (Fin (2 + m))) :=
    {rows | cols ∈ inverseTargetEvent (matrixFromRows A sigma rows) eps}
  let T : Set (Fin (2 + m) → EuclideanSpace ℂ (Fin (2 + m))) :=
    {rows | coordinateTargetColumns m C ∈
      inverseTargetEvent (matrixFromRows (leftMeanMatrix W A) sigma rows) eps}
  have hmap : Measurable (fun rows : Fin (2 + m) → EuclideanSpace ℂ (Fin (2 + m)) =>
      (matrixFromRows (leftMeanMatrix W A) sigma rows, coordinateTargetColumns m C)) :=
    (measurable_matrixFromRows (leftMeanMatrix W A) sigma).prodMk measurable_const
  have hTpre := (inverseTargetEvent_joint_measurable (2 + m) eps).preimage hmap
  have hT : MeasurableSet T := by
    simpa only [Set.preimage_ofPred_eq, Set.mem_ofPred_eq] using hTpre
  have hsub : S ⊆ leftRows W ⁻¹' T := by
    intro rows hrows
    exact inverseTarget_leftRows_transport A sigma eps cols U C hfactor W hWU rows hrows
  calc
    _ ≤ (Measure.pi (fun _ : Fin (2 + m) => properVectorGaussian (2 + m)))
        (leftRows W ⁻¹' T) := measure_mono hsub
    _ = ((Measure.pi (fun _ : Fin (2 + m) => properVectorGaussian (2 + m))).map
        (leftRows W)) T := (Measure.map_apply (leftRows_measurable W) hT).symm
    _ = (Measure.pi (fun _ : Fin (2 + m) => properVectorGaussian (2 + m))) T := by
      rw [properRows_left_unitary_law]
    _ ≤ ENNReal.ofReal (eps ^ 8 * ‖(detectorMatrix C.toContinuousLinearMap).det‖ ^ 4 /
        (24 * sigma ^ 8)) :=
      properGaussian_coordinate_inverse_target_tail m (leftMeanMatrix W A) C sigma eps hsigma heps
    _ = _ := by rw [hGram]

theorem properGaussian_fixed_target_tail {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ)
    (cols : Fin 2 → EuclideanSpace ℂ (Fin n))
    (sigma eps : ℝ) (hsigma : sigma ≠ 0) (heps : 0 ≤ eps) :
    (Measure.pi (fun _ : Fin n => properVectorGaussian n))
      {rows | cols ∈ inverseTargetEvent (matrixFromRows A sigma rows) eps} ≤
      ENNReal.ofReal (eps ^ 8 * ‖(twoColumnGram cols).det‖ ^ 2 / (24 * sigma ^ 8)) := by
  by_cases hi : Function.Injective (twoTargetCLM cols)
  · exact properGaussian_fixed_target_tail_of_injective A cols hi sigma eps hsigma heps
  · have hempty :
        {rows : Fin n → EuclideanSpace ℂ (Fin n) |
          cols ∈ inverseTargetEvent (matrixFromRows A sigma rows) eps} = ∅ := by
      ext rows
      constructor
      · intro hrows
        exact (hi (inverseTarget_target_injective (matrixFromRows A sigma rows) eps cols hrows)).elim
      · intro h
        exact False.elim h
    rw [hempty, measure_empty]
    exact zero_le

#print axioms inverseTarget_target_injective
#print axioms inverseTarget_leftRows_transport
#print axioms properGaussian_fixed_target_tail_of_injective
#print axioms properGaussian_fixed_target_tail
end SchurFormal.Gaussian
