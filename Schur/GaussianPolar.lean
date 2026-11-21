module

public import Schur.GaussianAngle

/-! The polar pushforward of the actual independent radial and angular laws. -/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

theorem measurable_complexPolarSymm : Measurable (Complex.polarCoord.symm) := by
  change Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p)
  simp only [Complex.polarCoord_symm_apply]
  fun_prop

theorem rayleigh_angle_polar_integral (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p, f (Complex.polarCoord.symm p) ∂(rayleighMeasure.prod angleMeasure)) =
      ∫⁻ z, f z ∂(complexGaussian 0 1) := by
  have hd : Measurable (fun z : ℂ =>
      ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2))) := by fun_prop
  rw [complexGaussian_zero_one_density,
    lintegral_withDensity_eq_lintegral_mul volume hd hf,
    ← Complex.lintegral_comp_polarCoord_symm]
  rw [rayleighMeasure, angleMeasure, prod_withDensity (by fun_prop) measurable_const,
    Measure.prod_restrict,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (g := fun p : ℝ × ℝ => f (Complex.polarCoord.symm p))
      (by simp only [Complex.polarCoord_symm_apply]; fun_prop)]
  apply setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  have hp0 : 0 ≤ p.1 := hp.1.le
  simp only [Pi.mul_apply, smul_eq_mul,
    Complex.norm_polarCoord_symm, sq_abs]
  rw [← mul_assoc]
  apply congrArg (fun coefficient : ℝ≥0∞ => coefficient * f (Complex.polarCoord.symm p))
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hp0]
  congr 1
  field_simp [Real.pi_ne_zero]

theorem rayleigh_angle_polar_map :
    (rayleighMeasure.prod angleMeasure).map Complex.polarCoord.symm =
      complexGaussian 0 1 := by
  apply Measure.ext
  intro s hs
  let f : ℂ → ℝ≥0∞ := s.indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator hs
  have h := (lintegral_map hf measurable_complexPolarSymm).trans
    (rayleigh_angle_polar_integral f hf)
  simpa only [f, lintegral_indicator hs, lintegral_const,
    Measure.restrict_apply_univ, one_mul] using h

#print axioms measurable_complexPolarSymm
#print axioms rayleigh_angle_polar_integral
#print axioms rayleigh_angle_polar_map

end SchurFormal.Gaussian
