module

public import Schur.GaussianFibreEllipsoid
public import Schur.GaussianRowProjection

/-! The literal two random rows induce the proved four-coordinate affine
Gaussian law after compression to a fixed orthonormal two-frame. -/

public section
namespace SchurFormal.Gaussian
open MeasureTheory
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def twoRowsCLM {n : ℕ}
    (rows : Fin 2 → EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] DetectorSpace :=
  LinearMap.toContinuousLinearMap
    (Matrix.toEuclideanLin (m := Fin 2) (n := Fin n) (𝕜 := ℂ)
      (fun i j => (rows i).ofLp j))

theorem twoRowsCLM_coordinate {n : ℕ}
    (rows : Fin 2 → EuclideanSpace ℂ (Fin n))
    (x : EuclideanSpace ℂ (Fin n)) (i : Fin 2) :
    (twoRowsCLM rows x).ofLp i =
      ∑ j : Fin n, (rows i).ofLp j * x.ofLp j := rfl

@[expose] noncomputable def twoRowCompression {n : ℕ}
    (D0 : DetectorSpace →L[ℂ] DetectorSpace)
    (Q : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (sigma : ℝ) (rows : Fin 2 → EuclideanSpace ℂ (Fin n)) :
    DetectorSpace →L[ℂ] DetectorSpace :=
  D0 + (sigma : ℂ) • (twoRowsCLM rows).comp Q.toContinuousLinearMap

theorem twoRowCompression_entry {n : ℕ}
    (D0 : DetectorSpace →L[ℂ] DetectorSpace)
    (Q : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (sigma : ℝ) (rows : Fin 2 → EuclideanSpace ℂ (Fin n)) (i j : Fin 2) :
    detectorMatrix (twoRowCompression D0 Q sigma rows) i j =
      detectorMatrix D0 i j + (sigma : ℂ) * (gaussianRowProjection Q (rows i)).ofLp j := by
  rw [detectorMatrix_column, detectorMatrix_column]
  change (D0 (EuclideanSpace.single j 1)).ofLp i +
    (sigma : ℂ) * (twoRowsCLM rows (Q (EuclideanSpace.single j 1))).ofLp i = _
  rw [twoRowsCLM_coordinate, gaussianRowProjection_coordinate]

theorem twoRowCompression_pack {n : ℕ}
    (D0 : DetectorSpace →L[ℂ] DetectorSpace)
    (Q : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (sigma : ℝ) (rows : Fin 2 → EuclideanSpace ℂ (Fin n)) :
    twoMatrixPack (detectorMatrix (twoRowCompression D0 Q sigma rows)) =
      twoMatrixPack (detectorMatrix D0) + (sigma : ℂ) •
        packTwoColumns (fun i => gaussianRowProjection Q (rows i)) := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · apply WithLp.ofLp_injective
    change (detectorMatrix (twoRowCompression D0 Q sigma rows) 0 0,
      detectorMatrix (twoRowCompression D0 Q sigma rows) 0 1) =
      (detectorMatrix D0 0 0 + (sigma : ℂ) * (gaussianRowProjection Q (rows 0)).ofLp 0,
        detectorMatrix D0 0 1 + (sigma : ℂ) * (gaussianRowProjection Q (rows 0)).ofLp 1)
    rw [twoRowCompression_entry, twoRowCompression_entry]
  · apply WithLp.ofLp_injective
    change (detectorMatrix (twoRowCompression D0 Q sigma rows) 1 0,
      detectorMatrix (twoRowCompression D0 Q sigma rows) 1 1) =
      (detectorMatrix D0 1 0 + (sigma : ℂ) * (gaussianRowProjection Q (rows 1)).ofLp 0,
        detectorMatrix D0 1 1 + (sigma : ℂ) * (gaussianRowProjection Q (rows 1)).ofLp 1)
    rw [twoRowCompression_entry, twoRowCompression_entry]

theorem properGaussian_twoRowCompression_law {n : ℕ}
    (D0 : DetectorSpace →L[ℂ] DetectorSpace)
    (Q : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) (sigma : ℝ) :
    (Measure.pi (fun _ : Fin 2 => properVectorGaussian n)).map
      (fun rows => twoMatrixPack (detectorMatrix (twoRowCompression D0 Q sigma rows))) =
      fourGaussian (fourMeanCoordinates (twoMatrixPack (detectorMatrix D0)))
        (NNReal.mk (sigma ^ 2) (sq_nonneg sigma)) := by
  have heq :
      (fun rows => twoMatrixPack (detectorMatrix (twoRowCompression D0 Q sigma rows))) =
      (fun rows => twoMatrixPack (detectorMatrix D0) + (sigma : ℂ) •
        packTwoColumns (fun i => gaussianRowProjection Q (rows i))) := by
    funext rows
    exact twoRowCompression_pack D0 Q sigma rows
  rw [heq]
  exact properGaussian_projected_affine_rows_pack_law Q _ sigma

#print axioms twoRowsCLM_coordinate
#print axioms twoRowCompression_entry
#print axioms twoRowCompression_pack
#print axioms properGaussian_twoRowCompression_law
end SchurFormal.Gaussian
