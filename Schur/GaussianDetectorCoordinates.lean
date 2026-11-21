module

public import Schur.GaussianProperVectors
public import Schur.GaussianDetectorGeometry

public section
namespace SchurFormal.Gaussian
open MeasureTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def detectorPairEquiv : DetectorSpace ≃ᵐ ℂ × ℂ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℂ)).symm.trans MeasurableEquiv.finTwoArrow

theorem detectorPairEquiv_apply (x : DetectorSpace) :
    detectorPairEquiv x = (x.ofLp 0, x.ofLp 1) := rfl

theorem properVectorGaussian_pair_law :
    (properVectorGaussian 2).map detectorPairEquiv =
      (complexGaussian 0 1).prod (complexGaussian 0 1) := by
  have hto : Measurable (WithLp.toLp 2 : (Fin 2 → ℂ) → DetectorSpace) :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℂ)).measurable
  rw [properVectorGaussian, Measure.map_map detectorPairEquiv.measurable hto]
  change (Measure.pi (fun _ : Fin 2 => complexGaussian 0 1)).map
    (MeasurableEquiv.finTwoArrow : (Fin 2 → ℂ) → ℂ × ℂ) = _
  exact (measurePreserving_finTwoArrow (complexGaussian 0 1)).map_eq

@[expose] noncomputable def detectorSecondEvent : Set DetectorSpace :=
  {y | ‖y.ofLp 0‖ ^ 2 < (1 / 2 : ℝ) ∧ (3 : ℝ) ≤ ‖y.ofLp 1‖ ^ 2}

theorem detectorSecondEvent_measurable : MeasurableSet detectorSecondEvent := by
  have h0 : Measurable (fun y : DetectorSpace => ‖y.ofLp 0‖ ^ 2) := by fun_prop
  have h1 : Measurable (fun y : DetectorSpace => ‖y.ofLp 1‖ ^ 2) := by fun_prop
  exact (measurableSet_lt h0 measurable_const).inter
    (measurableSet_le measurable_const h1)

theorem detectorSecondEvent_probability :
    properVectorGaussian 2 detectorSecondEvent =
      ENNReal.ofReal (Real.exp (-3) * (1 - Real.exp (-(1 / 2 : ℝ)))) := by
  let S : Set (ℂ × ℂ) :=
    {z | ‖z‖ ^ 2 < (1 / 2 : ℝ)} ×ˢ {z | (3 : ℝ) ≤ ‖z‖ ^ 2}
  have hs : detectorPairEquiv ⁻¹' S = detectorSecondEvent := by
    ext x
    simp [S, detectorPairEquiv_apply, detectorSecondEvent]
  have hnonneg : 0 ≤ 1 - Real.exp (-(1 / 2 : ℝ)) := by
    have h := Real.exp_le_one_iff.mpr (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    linarith
  calc
    _ = ((properVectorGaussian 2).map detectorPairEquiv) S := by
      rw [MeasurableEquiv.map_apply, hs]
    _ = ((complexGaussian 0 1).prod (complexGaussian 0 1)) S := by
      rw [properVectorGaussian_pair_law]
    _ = _ := by
      dsimp only [S]
      rw [Measure.prod_prod, complexGaussian_sqNorm_lt,
        complexGaussian_sqNorm_tail 3 (by norm_num),
        ← ENNReal.ofReal_mul hnonneg]
      congr 1
      ring

theorem detectorSecondEvent_rotated_probability
    (U : DetectorSpace ≃ₗᵢ[ℂ] DetectorSpace) :
    properVectorGaussian 2 {y | U y ∈ detectorSecondEvent} =
      ENNReal.ofReal (Real.exp (-3) * (1 - Real.exp (-(1 / 2 : ℝ)))) := by
  have hmap := Measure.map_apply (μ := properVectorGaussian 2)
    U.continuous.measurable detectorSecondEvent_measurable
  rw [properVectorGaussian_map_unitary U] at hmap
  calc
    _ = properVectorGaussian 2 detectorSecondEvent := hmap.symm
    _ = _ := detectorSecondEvent_probability

end SchurFormal.Gaussian
