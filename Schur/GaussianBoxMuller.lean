module

public import Schur.GaussianPolar

/-! Exact Box--Muller pushforward. Numerical truncation and dyadic quantisation
are separate statements and are not hypotheses of this distribution identity. -/

public section

open MeasureTheory ProbabilityTheory Set

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def boxMuller (p : ℝ × ℝ) : ℂ :=
  (unitRadius p.1 : ℂ) *
    (Real.cos (2 * Real.pi * p.2) + Complex.I * Real.sin (2 * Real.pi * p.2))

theorem boxMuller_eq_neg_polar (p : ℝ × ℝ) :
    boxMuller p = -Complex.polarCoord.symm (unitRadius p.1, unitAngle p.2) := by
  rw [Complex.polarCoord_symm_apply]
  simp [boxMuller, unitAngle, Real.cos_sub, Real.sin_sub, Real.cos_pi, Real.sin_pi]
  ring

theorem boxMuller_norm (p : ℝ × ℝ) : ‖boxMuller p‖ = unitRadius p.1 := by
  rw [boxMuller_eq_neg_polar, norm_neg, Complex.norm_polarCoord_symm, unitRadius,
    abs_of_nonneg (Real.sqrt_nonneg _)]

theorem boxMuller_norm_sq (p : ℝ × ℝ) (hu0 : 0 < p.1) (hu1 : p.1 < 1) :
    ‖boxMuller p‖ ^ 2 = -Real.log p.1 := by
  rw [boxMuller_norm, unitRadius, Real.sq_sqrt
    (neg_nonneg.mpr (Real.log_nonpos hu0.le hu1.le))]

theorem complexGaussian_one_neg :
    (complexGaussian 0 1).map (fun z : ℂ => -z) = complexGaussian 0 1 := by
  have h := complexGaussian_map_real_mul (0 : ℂ) 1 (-1)
  norm_num at h
  exact h

/-- The ideal expression has exactly the complex variance-one Gaussian law. -/
theorem boxMuller_law :
    (unitUniform.prod unitUniform).map boxMuller = complexGaussian 0 1 := by
  have hpm : Measurable (Prod.map unitRadius unitAngle) :=
    (measurable_unitRadius.comp measurable_fst).prodMk
      (measurable_unitAngle.comp measurable_snd)
  have hpairs : (unitUniform.prod unitUniform).map (Prod.map unitRadius unitAngle) =
      rayleighMeasure.prod angleMeasure := by
    rw [← Measure.map_prod_map _ _ measurable_unitRadius measurable_unitAngle,
      unitUniform_map_unitRadius, unitUniform_map_unitAngle]
  let centred : ℝ × ℝ → ℂ := fun p =>
    Complex.polarCoord.symm (unitRadius p.1, unitAngle p.2)
  have hc : Measurable centred := measurable_complexPolarSymm.comp hpm
  have hcentred : (unitUniform.prod unitUniform).map centred = complexGaussian 0 1 := by
    change (unitUniform.prod unitUniform).map
      (Complex.polarCoord.symm ∘ Prod.map unitRadius unitAngle) = _
    rw [← Measure.map_map measurable_complexPolarSymm hpm, hpairs, rayleigh_angle_polar_map]
  have hn : Measurable (fun z : ℂ => -z) := by fun_prop
  calc
    _ = ((unitUniform.prod unitUniform).map centred).map (fun z : ℂ => -z) := by
      rw [Measure.map_map hn hc]
      congr 1
      funext p
      exact boxMuller_eq_neg_polar p
    _ = complexGaussian 0 1 := by rw [hcentred, complexGaussian_one_neg]

#print axioms boxMuller_eq_neg_polar
#print axioms boxMuller_norm
#print axioms boxMuller_norm_sq
#print axioms complexGaussian_one_neg
#print axioms boxMuller_law

end SchurFormal.Gaussian
