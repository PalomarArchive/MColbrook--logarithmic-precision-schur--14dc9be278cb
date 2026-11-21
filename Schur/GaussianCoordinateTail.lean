module

public import Schur.GaussianInverseEvent
public import Schur.GaussianPhysicalRows
public import Schur.GaussianFibreTail

/-! Sharp fixed coordinate-target bound after actual averaging over every
remaining Gaussian row. -/

public section
namespace SchurFormal.Gaussian
open MeasureTheory SchurFormal.MatrixCompression SchurFormal.EigenvectorConstruction
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def coordinateTargetColumns (m : ℕ)
    (C : DetectorSpace ≃L[ℂ] DetectorSpace) :
    Fin 2 → EuclideanSpace ℂ (Fin (2 + m)) :=
  fun j => coordinateInclusionIsometry (firstTwoEmbedding m) (C (EuclideanSpace.single j 1))

theorem twoTargetImage_coordinateTargetColumns (m : ℕ)
    (C : DetectorSpace ≃L[ℂ] DetectorSpace) (v : DetectorSpace) :
    twoTargetImage (coordinateTargetColumns m C) v =
      coordinateInclusionIsometry (firstTwoEmbedding m) (C v) := by
  change (∑ j : Fin 2, v.ofLp j • coordinateInclusionIsometry (firstTwoEmbedding m)
    (C (coordinateVector j))) = _
  calc
    _ = coordinateInclusionIsometry (firstTwoEmbedding m)
        (C (∑ j : Fin 2, v.ofLp j • coordinateVector j)) := by
      simp only [map_sum, map_smul]
    _ = _ := congrArg (fun x => coordinateInclusionIsometry (firstTwoEmbedding m) (C x))
      (euclidean_coordinate_sum v).symm

theorem inverseTarget_split_fibre_subset {m : ℕ}
    (A : Matrix (Fin (2 + m)) (Fin (2 + m)) ℂ) (sigma eps : ℝ)
    (C : DetectorSpace ≃L[ℂ] DetectorSpace)
    (tail : Fin m → EuclideanSpace ℂ (Fin (2 + m))) :
    {head : Fin 2 → EuclideanSpace ℂ (Fin (2 + m)) |
      coordinateTargetColumns m C ∈ inverseTargetEvent (n := 2 + m)
        (matrixFromRows A sigma ((firstTwoRowsEquiv m (2 + m)).symm (head, tail))) eps} ⊆
      twoRowInverseTargetEvent (n := 2 + m)
        (Matrix.toEuclideanCLM (n := Fin (2 + m)) (𝕜 := ℂ)
          (matrixFromRows A sigma (zeroHeadRows m tail)))
        (coordinateInclusionIsometry (firstTwoEmbedding m)) C sigma eps := by
  intro head hhead
  obtain ⟨E, hE, hconorm⟩ := inverseTargetEvent_witness (n := 2 + m)
    (matrixFromRows A sigma ((firstTwoRowsEquiv m (2 + m)).symm (head, tail))) eps
    (coordinateTargetColumns m C) hhead
  refine ⟨E, ?_, ?_⟩
  · intro x
    calc
      _ = Matrix.toEuclideanCLM (n := Fin (2 + m)) (𝕜 := ℂ)
          (matrixFromRows A sigma ((firstTwoRowsEquiv m (2 + m)).symm (head, tail))) x := by
        change E.toContinuousLinearMap x = _
        rw [hE]
      _ = _ := splitRows_operator A sigma head tail x
  · intro v
    rw [← twoTargetImage_coordinateTargetColumns m C v]
    exact hconorm v

theorem properGaussian_coordinate_inverse_target_tail (m : ℕ)
    (A : Matrix (Fin (2 + m)) (Fin (2 + m)) ℂ)
    (C : DetectorSpace ≃L[ℂ] DetectorSpace)
    (sigma eps : ℝ) (hsigma : sigma ≠ 0) (heps : 0 ≤ eps) :
    (Measure.pi (fun _ : Fin (2 + m) => properVectorGaussian (2 + m)))
      {rows | coordinateTargetColumns m C ∈
        inverseTargetEvent (n := 2 + m) (matrixFromRows A sigma rows) eps} ≤
      ENNReal.ofReal (eps ^ 8 * ‖(detectorMatrix C.toContinuousLinearMap).det‖ ^ 4 /
        (24 * sigma ^ 8)) := by
  let S : Set (Fin (2 + m) → EuclideanSpace ℂ (Fin (2 + m))) :=
    {rows | coordinateTargetColumns m C ∈ inverseTargetEvent (n := 2 + m) (matrixFromRows A sigma rows) eps}
  let T := (firstTwoRowsEquiv m (2 + m)).symm ⁻¹' S
  let b := ENNReal.ofReal (eps ^ 8 * ‖(detectorMatrix C.toContinuousLinearMap).det‖ ^ 4 /
    (24 * sigma ^ 8))
  have hmap : Measurable (fun rows : Fin (2+m) → EuclideanSpace ℂ (Fin (2+m)) =>
      (matrixFromRows A sigma rows,coordinateTargetColumns m C)) :=
    (measurable_matrixFromRows A sigma).prodMk measurable_const
  have hS : MeasurableSet S := by
    have hh := (inverseTargetEvent_joint_measurable (2+m) eps).preimage hmap
    simpa only [Set.preimage_setOf_eq,S] using hh
  have hT : MeasurableSet T :=
    hS.preimage (firstTwoRowsEquiv m (2 + m)).symm.measurable
  have hfibre (tail : Fin m → EuclideanSpace ℂ (Fin (2 + m))) :
      (Measure.pi (fun _ : Fin 2 => properVectorGaussian (2 + m)))
        ((fun head => (head, tail)) ⁻¹' T) ≤ b := by
    calc
      _ ≤ (Measure.pi (fun _ : Fin 2 => properVectorGaussian (2 + m)))
        (twoRowInverseTargetEvent (n := 2 + m)
          (Matrix.toEuclideanCLM (n := Fin (2 + m)) (𝕜 := ℂ)
            (matrixFromRows A sigma (zeroHeadRows m tail)))
          (coordinateInclusionIsometry (firstTwoEmbedding m)) C sigma eps) :=
        measure_mono (inverseTarget_split_fibre_subset A sigma eps C tail)
      _ ≤ _ := properGaussian_twoRow_inverse_target_tail
        (Matrix.toEuclideanCLM (n := Fin (2 + m)) (𝕜 := ℂ)
          (matrixFromRows A sigma (zeroHeadRows m tail)))
        (coordinateInclusionIsometry (firstTwoEmbedding m)) C sigma eps hsigma heps
  calc
    _ = (((Measure.pi (fun _ : Fin 2 => properVectorGaussian (2 + m))).prod
        (Measure.pi (fun _ : Fin m => properVectorGaussian (2 + m)))).map
          (firstTwoRowsEquiv m (2 + m)).symm) S := by
      rw [properRows_firstTwo_inverse_law]
    _ = ((Measure.pi (fun _ : Fin 2 => properVectorGaussian (2 + m))).prod
        (Measure.pi (fun _ : Fin m => properVectorGaussian (2 + m)))) T := by
      rw [MeasurableEquiv.map_apply]
    _ = ∫⁻ tail, (Measure.pi (fun _ : Fin 2 => properVectorGaussian (2 + m)))
        ((fun head => (head, tail)) ⁻¹' T)
        ∂Measure.pi (fun _ : Fin m => properVectorGaussian (2 + m)) :=
      Measure.prod_apply_symm hT
    _ ≤ ∫⁻ _tail, b ∂Measure.pi (fun _ : Fin m => properVectorGaussian (2 + m)) :=
      lintegral_mono hfibre
    _ = b := by rw [lintegral_const, measure_univ, mul_one]

#print axioms twoTargetImage_coordinateTargetColumns
#print axioms inverseTarget_split_fibre_subset
#print axioms properGaussian_coordinate_inverse_target_tail
end SchurFormal.Gaussian
