module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-! Actual scalar complex Gaussian laws and their shifted small-ball estimate.
The real and imaginary coordinates are independent Gaussians of variance v/2.
No probabilistic event bound is assumed as an input. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Real

namespace SchurFormal.Gaussian

/-- Complex Gaussian with mean mu and E|Z-mu|^2 = v. -/
@[expose] noncomputable def complexGaussian (mu : ℂ) (v : ℝ≥0) : Measure ℂ :=
  ((gaussianReal mu.re (v / 2)).prod (gaussianReal mu.im (v / 2))).map
    Complex.measurableEquivRealProd.symm

instance complexGaussian_isProbability (mu : ℂ) (v : ℝ≥0) :
    IsProbabilityMeasure (complexGaussian mu v) := by
  unfold complexGaussian
  infer_instance

instance complexGaussian_isGaussian (mu : ℂ) (v : ℝ≥0) :
    IsGaussian (complexGaussian mu v) := by
  change IsGaussian (((gaussianReal mu.re (v / 2)).prod (gaussianReal mu.im (v / 2))).map
    Complex.equivRealProdCLM.symm)
  infer_instance

theorem complexGaussian_map_re (mu : ℂ) (v : ℝ≥0) :
    (complexGaussian mu v).map Complex.re = gaussianReal mu.re (v / 2) := by
  unfold complexGaussian
  rw [Measure.map_map (by fun_prop) Complex.measurableEquivRealProd.symm.measurable]
  change ((gaussianReal mu.re (v / 2)).prod (gaussianReal mu.im (v / 2))).map Prod.fst = _
  simp

theorem complexGaussian_map_im (mu : ℂ) (v : ℝ≥0) :
    (complexGaussian mu v).map Complex.im = gaussianReal mu.im (v / 2) := by
  unfold complexGaussian
  rw [Measure.map_map (by fun_prop) Complex.measurableEquivRealProd.symm.measurable]
  change ((gaussianReal mu.re (v / 2)).prod (gaussianReal mu.im (v / 2))).map Prod.snd = _
  simp

/-- Variance two in the complex convention is the standard real Gaussian on C. -/
theorem complexGaussian_two_eq_stdGaussian : complexGaussian 0 2 = stdGaussian ℂ := by
  have hprod := (measurePreserving_finTwoArrow (gaussianReal 0 1)).map_eq
  rw [complexGaussian]
  norm_num only [Complex.zero_re, Complex.zero_im, div_self (by norm_num : (2 : ℝ≥0) ≠ 0)]
  rw [← hprod, Measure.map_map Complex.measurableEquivRealProd.symm.measurable
    MeasurableEquiv.finTwoArrow.measurable,
    stdGaussian_eq_map_pi_orthonormalBasis Complex.orthonormalBasisOneI]
  congr 1
  funext x
  apply Complex.ext <;>
    simp [Fin.sum_univ_two, Complex.orthonormalBasisOneI, Complex.basisOneI]

/-- The real Gaussian density is bounded by its value at the mean. -/
theorem gaussianPDFReal_le_peak (mu : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal mu v x ≤ (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by
  have hexp : Real.exp (-(x - mu) ^ 2 / (2 * (v : ℝ))) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  unfold gaussianPDFReal
  exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (mul_one _)

/-- Global density domination for a nondegenerate real Gaussian. -/
theorem gaussianReal_le_peak_smul_volume (mu : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    gaussianReal mu v ≤
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹) • (volume : Measure ℝ) := by
  rw [gaussianReal_of_var_ne_zero mu hv, ← withDensity_const]
  apply withDensity_mono
  exact ae_of_all _ (fun x => ENNReal.ofReal_mono (gaussianPDFReal_le_peak mu v x))

/-- Global sharp density domination for an actual complex Gaussian law. -/
theorem complexGaussian_le_peak_smul_volume (mu : ℂ) (v : ℝ≥0) (hv : v ≠ 0) :
    complexGaussian mu v ≤
      ENNReal.ofReal ((Real.pi * (v : ℝ))⁻¹) • (volume : Measure ℂ) := by
  have hv2 : v / 2 ≠ 0 := div_ne_zero hv (by norm_num)
  let c : ℝ≥0∞ := ENNReal.ofReal ((Real.sqrt (2 * Real.pi * ((v / 2 : ℝ≥0) : ℝ)))⁻¹)
  have hprod := Measure.prod_mono
    (gaussianReal_le_peak_smul_volume mu.re (v / 2) hv2)
    (gaussianReal_le_peak_smul_volume mu.im (v / 2) hv2)
  change (gaussianReal mu.re (v / 2)).prod (gaussianReal mu.im (v / 2)) ≤
    (c • (volume : Measure ℝ)).prod (c • (volume : Measure ℝ)) at hprod
  rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul] at hprod
  have hmap := Measure.map_mono hprod Complex.measurableEquivRealProd.symm.measurable
  have hvol : (volume : Measure (ℝ × ℝ)).map Complex.measurableEquivRealProd.symm =
      (volume : Measure ℂ) := Complex.volume_preserving_equiv_real_prod.symm.map_eq
  change complexGaussian mu v ≤
    ((c * c) • (volume : Measure (ℝ × ℝ))).map Complex.measurableEquivRealProd.symm at hmap
  rw [Measure.map_smul _ Complex.measurableEquivRealProd.symm.measurable.aemeasurable,
    hvol] at hmap
  have hc : c * c = ENNReal.ofReal ((Real.pi * (v : ℝ))⁻¹) := by
    dsimp [c]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [← mul_inv_rev, ← pow_two, Real.sq_sqrt (by positivity)]
    congr 1
    ring
  simpa only [hc] using hmap

/-- Sharp shifted small-ball estimate, including arbitrary deterministic means. -/
theorem complexGaussian_ball_le (mu a : ℂ) (v : ℝ≥0) (hv : v ≠ 0)
    (r : ℝ) (hr : 0 ≤ r) :
    complexGaussian mu v (Metric.ball a r) ≤ ENNReal.ofReal (r ^ 2 / (v : ℝ)) := by
  have hv0 : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have h := complexGaussian_le_peak_smul_volume mu v hv (Metric.ball a r)
  change complexGaussian mu v (Metric.ball a r) ≤
    ENNReal.ofReal ((Real.pi * (v : ℝ))⁻¹) * volume (Metric.ball a r) at h
  calc
    _ ≤ ENNReal.ofReal ((Real.pi * (v : ℝ))⁻¹) * volume (Metric.ball a r) := h
    _ = ENNReal.ofReal (r ^ 2 / (v : ℝ)) := by
      rw [Complex.volume_ball, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      change (Real.pi * (v : ℝ))⁻¹ * (r ^ 2 * Real.pi) = r ^ 2 / (v : ℝ)
      field_simp

theorem complexGaussian_closedBall_le (mu a : ℂ) (v : ℝ≥0) (hv : v ≠ 0)
    (r : ℝ) (hr : 0 ≤ r) :
    complexGaussian mu v (Metric.closedBall a r) ≤ ENNReal.ofReal (r ^ 2 / (v : ℝ)) := by
  have hv0 : 0 < (v : ℝ) := by exact_mod_cast (pos_iff_ne_zero.mpr hv)
  have h := complexGaussian_le_peak_smul_volume mu v hv (Metric.closedBall a r)
  change complexGaussian mu v (Metric.closedBall a r) ≤
    ENNReal.ofReal ((Real.pi * (v : ℝ))⁻¹) * volume (Metric.closedBall a r) at h
  calc
    _ ≤ ENNReal.ofReal ((Real.pi * (v : ℝ))⁻¹) * volume (Metric.closedBall a r) := h
    _ = ENNReal.ofReal (r ^ 2 / (v : ℝ)) := by
      rw [Complex.volume_closedBall, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (sq_nonneg r),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      change (Real.pi * (v : ℝ))⁻¹ * (r ^ 2 * Real.pi) = r ^ 2 / (v : ℝ)
      field_simp

theorem complexGaussian_singleton (mu a : ℂ) (v : ℝ≥0) (hv : v ≠ 0) :
    complexGaussian mu v {a} = 0 := by
  have h := complexGaussian_closedBall_le mu a v hv 0 (by norm_num)
  simpa only [Metric.closedBall_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    zero_div, ENNReal.ofReal_zero, nonpos_iff_eq_zero] using h

/-- A real coisometry sends the actual standard Gaussian law to the standard law. -/
theorem stdGaussian_map_of_adjoint_norm
    {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (L : E →L[ℝ] F) (hL : ∀ t, ‖L.adjoint t‖ = ‖t‖) :
    (stdGaussian E).map L = stdGaussian F := by
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [← ContinuousLinearMap.adjoint_inner_right]
  change charFun (stdGaussian E) (L.adjoint t) = charFun (stdGaussian F) t
  rw [charFun_stdGaussian, charFun_stdGaussian, hL]

/-- Compatibility of the real and complex Euclidean inner products. -/
theorem euclidean_real_inner_eq_re_inner {n : ℕ}
    (u x : EuclideanSpace ℂ (Fin n)) : inner ℝ u x = (inner ℂ u x).re := by
  simp only [PiLp.inner_apply]
  change ∑ i, inner ℝ (u.ofLp i) (x.ofLp i) =
    Complex.reCLM (∑ i, inner ℂ (u.ofLp i) (x.ofLp i))
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact real_inner_eq_re_inner ℂ _ _

/-- A complex unit-vector projection has the actual standard complex scalar law,
with real coordinate variance one. -/
theorem stdGaussian_map_inner {n : ℕ} (u : EuclideanSpace ℂ (Fin n)) (hu : ‖u‖ = 1) :
    (stdGaussian (EuclideanSpace ℂ (Fin n))).map (innerSL ℂ u) = stdGaussian ℂ := by
  let L : EuclideanSpace ℂ (Fin n) →L[ℝ] ℂ := (innerSL ℂ u).restrictScalars ℝ
  change (stdGaussian (EuclideanSpace ℂ (Fin n))).map L = stdGaussian ℂ
  apply stdGaussian_map_of_adjoint_norm L
  intro t
  have hadj : L.adjoint t = t • u := by
    apply ext_inner_right ℝ
    intro x
    rw [ContinuousLinearMap.adjoint_inner_left]
    rw [real_inner_eq_re_inner ℂ t (L x), euclidean_real_inner_eq_re_inner (t • u) x]
    simp [L, inner_smul_left, RCLike.inner_apply, mul_comm]
  rw [hadj, norm_smul, hu, mul_one]

theorem stdGaussian_inner_ball_le {n : ℕ}
    (u : EuclideanSpace ℂ (Fin n)) (hu : ‖u‖ = 1) (a : ℂ) (r : ℝ) (hr : 0 ≤ r) :
    ((stdGaussian (EuclideanSpace ℂ (Fin n))).map (innerSL ℂ u)) (Metric.ball a r) ≤
      ENNReal.ofReal (r ^ 2 / 2) := by
  rw [stdGaussian_map_inner u hu, ← complexGaussian_two_eq_stdGaussian]
  exact complexGaussian_ball_le 0 a 2 (by norm_num) r hr

/-- A shifted and scaled unit-vector projection, with the sharp variance factor.
For paper noise gamma/sqrt(n), take sigma=gamma/sqrt(2*n) in this real convention. -/
theorem stdGaussian_affine_inner_smallBall {n : ℕ}
    (u : EuclideanSpace ℂ (Fin n)) (hu : ‖u‖ = 1) (a : ℂ)
    (sigma : ℝ) (hsigma : 0 < sigma) (r : ℝ) (hr : 0 ≤ r) :
    (stdGaussian (EuclideanSpace ℂ (Fin n)))
      {x | ‖a + (sigma : ℂ) * inner ℂ u x‖ < r} ≤
      ENNReal.ofReal (r ^ 2 / (2 * sigma ^ 2)) := by
  let S : Set ℂ := {z | ‖a + (sigma : ℂ) * z‖ < r}
  have hS : MeasurableSet S := by
    apply IsOpen.measurableSet
    exact isOpen_lt (by fun_prop) continuous_const
  have hpre : (stdGaussian (EuclideanSpace ℂ (Fin n)))
      {x | ‖a + (sigma : ℂ) * inner ℂ u x‖ < r} =
      ((stdGaussian (EuclideanSpace ℂ (Fin n))).map (innerSL ℂ u)) S := by
    rw [Measure.map_apply (by fun_prop) hS]
    rfl
  rw [hpre, stdGaussian_map_inner u hu]
  have hsigmaC : (sigma : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hsigma)
  have hsub : S ⊆ Metric.ball (-a / (sigma : ℂ)) (r / sigma) := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm]
    have hid : a + (sigma : ℂ) * z =
        (sigma : ℂ) * (z - (-a / (sigma : ℂ))) := by
      field_simp [hsigmaC]
      ring
    change ‖a + (sigma : ℂ) * z‖ < r at hz
    rw [hid, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsigma] at hz
    exact (lt_div_iff₀ hsigma).mpr (by nlinarith)
  calc
    stdGaussian ℂ S ≤ stdGaussian ℂ (Metric.ball (-a / (sigma : ℂ)) (r / sigma)) :=
      measure_mono hsub
    _ ≤ ENNReal.ofReal ((r / sigma) ^ 2 / 2) := by
      rw [← complexGaussian_two_eq_stdGaussian]
      exact complexGaussian_ball_le 0 _ 2 (by norm_num) _ (div_nonneg hr hsigma.le)
    _ = ENNReal.ofReal (r ^ 2 / (2 * sigma ^ 2)) := by
      congr 1
      field_simp

#print axioms complexGaussian_isProbability
#print axioms complexGaussian_isGaussian
#print axioms complexGaussian_map_re
#print axioms complexGaussian_map_im
#print axioms complexGaussian_two_eq_stdGaussian
#print axioms gaussianPDFReal_le_peak
#print axioms gaussianReal_le_peak_smul_volume
#print axioms complexGaussian_le_peak_smul_volume
#print axioms complexGaussian_ball_le
#print axioms complexGaussian_closedBall_le
#print axioms complexGaussian_singleton
#print axioms stdGaussian_map_of_adjoint_norm
#print axioms euclidean_real_inner_eq_re_inner
#print axioms stdGaussian_map_inner
#print axioms stdGaussian_inner_ball_le
#print axioms stdGaussian_affine_inner_smallBall

end SchurFormal.Gaussian
