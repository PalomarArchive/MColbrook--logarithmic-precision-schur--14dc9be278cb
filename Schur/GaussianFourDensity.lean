module

public import Schur.GaussianScalar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Exact real-eight-dimensional Gaussian small-ball constant. The coordinates
have arbitrary means and a common positive complex variance. -/

public section
open MeasureTheory
open scoped NNReal
namespace SchurFormal.Gaussian
set_option backward.isDefEq.respectTransparency false

abbrev GaussianPairSpace := WithLp 2 (ℂ × ℂ)
abbrev GaussianFourSpace := WithLp 2 (GaussianPairSpace × GaussianPairSpace)

@[expose] noncomputable def pairGaussian (a : ℂ × ℂ) (v : ℝ≥0) :
    Measure GaussianPairSpace :=
  ((complexGaussian a.1 v).prod (complexGaussian a.2 v)).map (WithLp.toLp 2)

instance pairGaussian_probability (a : ℂ × ℂ) (v : ℝ≥0) :
    IsProbabilityMeasure (pairGaussian a v) := by
  unfold pairGaussian
  infer_instance

@[expose] noncomputable def fourGaussian (a : (ℂ × ℂ) × (ℂ × ℂ)) (v : ℝ≥0) :
    Measure GaussianFourSpace :=
  ((pairGaussian a.1 v).prod (pairGaussian a.2 v)).map (WithLp.toLp 2)

instance fourGaussian_probability (a : (ℂ × ℂ) × (ℂ × ℂ)) (v : ℝ≥0) :
    IsProbabilityMeasure (fourGaussian a v) := by
  unfold fourGaussian
  infer_instance

theorem gaussianPair_finrank : Module.finrank ℝ GaussianPairSpace = 4 := by
  rw [(WithLp.linearEquiv 2 ℝ (ℂ × ℂ)).finrank_eq, Module.finrank_prod]
  norm_num

theorem gaussianFour_finrank : Module.finrank ℝ GaussianFourSpace = 8 := by
  rw [(WithLp.linearEquiv 2 ℝ (GaussianPairSpace × GaussianPairSpace)).finrank_eq,
    Module.finrank_prod, gaussianPair_finrank]

theorem pairGaussian_le_peak_volume (a : ℂ × ℂ) (v : ℝ≥0) (hv : v ≠ 0) :
    pairGaussian a v ≤
      ENNReal.ofReal ((Real.pi * (v : ℝ))⁻¹) ^ 2 •
        (volume : Measure GaussianPairSpace) := by
  have hp := Measure.prod_mono
    (complexGaussian_le_peak_smul_volume a.1 v hv)
    (complexGaussian_le_peak_smul_volume a.2 v hv)
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul] at hp
  have hto : Measurable (WithLp.toLp 2 : ℂ × ℂ → GaussianPairSpace) :=
    (WithLp.volume_preserving_toLp ℂ ℂ).measurable
  have hm := Measure.map_mono hp hto
  change pairGaussian a v ≤
    ((ENNReal.ofReal ((Real.pi * (v : ℝ))⁻¹) *
      ENNReal.ofReal ((Real.pi * (v : ℝ))⁻¹)) •
        (volume : Measure (ℂ × ℂ))).map (WithLp.toLp 2) at hm
  rw [Measure.map_smul _ hto.aemeasurable,
    (WithLp.volume_preserving_toLp ℂ ℂ).map_eq] at hm
  simpa only [pow_two] using hm

theorem fourGaussian_le_peak_volume
    (a : (ℂ × ℂ) × (ℂ × ℂ)) (v : ℝ≥0) (hv : v ≠ 0) :
    fourGaussian a v ≤
      ENNReal.ofReal ((Real.pi * (v : ℝ))⁻¹) ^ 4 •
        (volume : Measure GaussianFourSpace) := by
  have hp := Measure.prod_mono
    (pairGaussian_le_peak_volume a.1 v hv)
    (pairGaussian_le_peak_volume a.2 v hv)
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul] at hp
  have hto : Measurable
      (WithLp.toLp 2 : GaussianPairSpace × GaussianPairSpace → GaussianFourSpace) :=
    (WithLp.volume_preserving_toLp GaussianPairSpace GaussianPairSpace).measurable
  have hm := Measure.map_mono hp hto
  change fourGaussian a v ≤
    ((ENNReal.ofReal ((Real.pi * (v : ℝ))⁻¹) ^ 2 *
      ENNReal.ofReal ((Real.pi * (v : ℝ))⁻¹) ^ 2) •
        (volume : Measure (GaussianPairSpace × GaussianPairSpace))).map (WithLp.toLp 2) at hm
  rw [Measure.map_smul _ hto.aemeasurable,
    (WithLp.volume_preserving_toLp GaussianPairSpace GaussianPairSpace).map_eq] at hm
  convert hm using 1
  congr 1
  ring

theorem gaussianFour_closedBall_volume (x : GaussianFourSpace) (r : ℝ) :
    volume (Metric.closedBall x r) =
      ENNReal.ofReal r ^ 8 * ENNReal.ofReal (Real.pi ^ 4 / 24) := by
  have hd : Module.finrank ℝ GaussianFourSpace = 2 * 4 := by
    rw [gaussianFour_finrank]
  convert InnerProductSpace.volume_closedBall_of_dim_even hd x r using 1
  norm_num [gaussianFour_finrank, Nat.factorial]

theorem fourGaussian_closedBall_le
    (a : (ℂ × ℂ) × (ℂ × ℂ)) (v : ℝ≥0) (hv : v ≠ 0)
    (x : GaussianFourSpace) (r : ℝ) (hr : 0 ≤ r) :
    fourGaussian a v (Metric.closedBall x r) ≤
      ENNReal.ofReal (r ^ 8 / (24 * (v : ℝ) ^ 4)) := by
  have h := fourGaussian_le_peak_volume a v hv (Metric.closedBall x r)
  change fourGaussian a v (Metric.closedBall x r) ≤
    ENNReal.ofReal ((Real.pi * (v : ℝ))⁻¹) ^ 4 *
      volume (Metric.closedBall x r) at h
  rw [gaussianFour_closedBall_volume] at h
  have hvpos : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hc :
      ENNReal.ofReal ((Real.pi * (v : ℝ))⁻¹) ^ 4 *
        (ENNReal.ofReal r ^ 8 * ENNReal.ofReal (Real.pi ^ 4 / 24)) =
        ENNReal.ofReal (r ^ 8 / (24 * (v : ℝ) ^ 4)) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hr,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rwa [hc] at h

#print axioms gaussianPair_finrank
#print axioms gaussianFour_finrank
#print axioms pairGaussian_le_peak_volume
#print axioms fourGaussian_le_peak_volume
#print axioms gaussianFour_closedBall_volume
#print axioms fourGaussian_closedBall_le
end SchurFormal.Gaussian
