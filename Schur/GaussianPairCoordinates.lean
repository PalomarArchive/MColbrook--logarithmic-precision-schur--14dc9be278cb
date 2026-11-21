module

public import Schur.GaussianJacobian
public import Schur.GaussianDetectorCoordinates
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Exact isometric packing of two complex Gaussian columns into the
real-eight-dimensional space used by the density and Jacobian bounds. -/

public section
namespace SchurFormal.Gaussian
open MeasureTheory
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def pairEuclideanIsometry : GaussianPairSpace ≃ₗᵢ[ℂ] DetectorSpace where
  toLinearEquiv := pairCoordinateEquiv.trans
    (WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).symm
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, WithLp.prod_norm_sq_eq_of_L2]
    rfl

theorem pairEuclideanIsometry_apply (x : GaussianPairSpace) :
    pairEuclideanIsometry x = WithLp.toLp 2 (pairCoordinateEquiv x) := rfl

theorem pairMatrixMap_euclidean (C : Matrix (Fin 2) (Fin 2) ℂ)
    (x : GaussianPairSpace) :
    pairEuclideanIsometry (pairMatrixMap C x) =
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) C (pairEuclideanIsometry x) := by
  rw [pairEuclideanIsometry_apply, pairEuclideanIsometry_apply,
    Matrix.toEuclideanCLM_toLp]
  apply WithLp.ofLp_injective
  change pairCoordinateEquiv (pairCoordinateEquiv.symm
    (Matrix.toLin' C (pairCoordinateEquiv x))) = _
  rw [pairCoordinateEquiv.apply_symm_apply]
  rfl

theorem pairMatrixMap_euclidean_symm (C : Matrix (Fin 2) (Fin 2) ℂ)
    (x : DetectorSpace) :
    pairMatrixMap C (pairEuclideanIsometry.symm x) =
      pairEuclideanIsometry.symm (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) C x) := by
  apply pairEuclideanIsometry.injective
  rw [pairMatrixMap_euclidean, pairEuclideanIsometry.apply_symm_apply,
    pairEuclideanIsometry.apply_symm_apply]

@[expose] noncomputable def packTwoColumns (cols : Fin 2 → DetectorSpace) :
    GaussianFourSpace :=
  WithLp.toLp 2 (pairEuclideanIsometry.symm (cols 0),
    pairEuclideanIsometry.symm (cols 1))

theorem packTwoColumns_norm_sq (cols : Fin 2 → DetectorSpace) :
    ‖packTwoColumns cols‖ ^ 2 = ∑ j : Fin 2, ‖cols j‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [packTwoColumns]

theorem fourColumnMap_pack (C : Matrix (Fin 2) (Fin 2) ℂ)
    (cols : Fin 2 → DetectorSpace) :
    fourColumnMap C (packTwoColumns cols) =
      packTwoColumns (fun j => Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) C (cols j)) := by
  change WithLp.toLp 2
      (pairMatrixMap C (pairEuclideanIsometry.symm (cols 0)),
        pairMatrixMap C (pairEuclideanIsometry.symm (cols 1))) = _
  rw [pairMatrixMap_euclidean_symm, pairMatrixMap_euclidean_symm]
  rfl

theorem properVectorGaussian_two_pair_map :
    (properVectorGaussian 2).map pairEuclideanIsometry.symm =
      pairGaussian (0, 0) 1 := by
  have hto : Measurable (WithLp.toLp 2 : ℂ × ℂ → GaussianPairSpace) :=
    (WithLp.volume_preserving_toLp ℂ ℂ).measurable
  calc
    _ = ((properVectorGaussian 2).map detectorPairEquiv).map (WithLp.toLp 2) := by
      rw [Measure.map_map hto detectorPairEquiv.measurable]
      rfl
    _ = _ := by rw [properVectorGaussian_pair_law]; rfl

theorem properGaussian_two_columns_pack_law :
    (Measure.pi (fun _ : Fin 2 => properVectorGaussian 2)).map packTwoColumns =
      fourGaussian ((0, 0), (0, 0)) 1 := by
  let g : DetectorSpace × DetectorSpace → GaussianPairSpace × GaussianPairSpace :=
    fun p => (pairEuclideanIsometry.symm p.1, pairEuclideanIsometry.symm p.2)
  have hg : Measurable g := by fun_prop
  have ht : Measurable
      (WithLp.toLp 2 : GaussianPairSpace × GaussianPairSpace → GaussianFourSpace) :=
    (WithLp.volume_preserving_toLp GaussianPairSpace GaussianPairSpace).measurable
  have hfin := (measurePreserving_finTwoArrow (properVectorGaussian 2)).map_eq
  have hprod : ((properVectorGaussian 2).prod (properVectorGaussian 2)).map g =
      (pairGaussian (0, 0) 1).prod (pairGaussian (0, 0) 1) := by
    rw [← properVectorGaussian_two_pair_map, Measure.map_prod_map _ _
      pairEuclideanIsometry.symm.continuous.measurable
      pairEuclideanIsometry.symm.continuous.measurable]
    rfl
  calc
    _ = (((Measure.pi (fun _ : Fin 2 => properVectorGaussian 2)).map
      MeasurableEquiv.finTwoArrow).map g).map (WithLp.toLp 2) := by
      rw [Measure.map_map ht hg,
        Measure.map_map (ht.comp hg) MeasurableEquiv.finTwoArrow.measurable]
      rfl
    _ = _ := by rw [hfin, hprod]; rfl

#print axioms pairEuclideanIsometry_apply
#print axioms pairMatrixMap_euclidean
#print axioms pairMatrixMap_euclidean_symm
#print axioms packTwoColumns_norm_sq
#print axioms fourColumnMap_pack
#print axioms properVectorGaussian_two_pair_map
#print axioms properGaussian_two_columns_pack_law
end SchurFormal.Gaussian
