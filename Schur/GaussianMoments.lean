module

public import Schur.GaussianRadial
public import Mathlib.Probability.Distributions.Exponential

/-! Exact scalar moments for the actual variance-one complex Gaussian law.
The moment calculation reuses the kernel-checked Gamma density normalisation. -/

public section
namespace SchurFormal.Gaussian
open MeasureTheory ProbabilityTheory Set
set_option backward.isDefEq.respectTransparency false

instance expMeasure_one_probability : IsProbabilityMeasure (expMeasure 1) :=
  isProbabilityMeasure_expMeasure (by norm_num)

instance expMeasure_one_nullSingleton : NullSingletonClass (expMeasure 1) := by
  refine ⟨fun x => ?_⟩
  change (volume.withDensity (gammaPDF 1 1)) {x} = 0
  rw [withDensity_apply _ (measurableSet_singleton x)]
  simp

theorem expMeasure_one_Iio (t : ℝ) :
    expMeasure 1 (Iio t) = ENNReal.ofReal (1 - Real.exp (-t)) := by
  rw [measure_congr (Iio_ae_eq_Iic (μ := expMeasure 1))]
  change (volume.withDensity (gammaPDF 1 1)) (Iic t) = _
  rw [withDensity_apply _ measurableSet_Iic]
  have h := lintegral_exponentialPDF_eq_antiDeriv (by norm_num : (0 : ℝ) < 1) t
  change (∫⁻ x in Iic t, gammaPDF 1 1 x) =
    ENNReal.ofReal (if 0 ≤ t then 1 - Real.exp (-(1 * t)) else 0) at h
  rw [h]
  by_cases ht : 0 ≤ t
  · simp [ht]
  · have he : 1 ≤ Real.exp (-t) := Real.one_le_exp_iff.mpr (by linarith)
    simp [ht, ENNReal.ofReal_eq_zero.mpr (by linarith : 1 - Real.exp (-t) ≤ 0)]

theorem complexGaussian_sqNorm_exponential_law :
    (complexGaussian 0 1).map (fun z : ℂ => ‖z‖ ^ 2) = expMeasure 1 := by
  have hf : Measurable (fun z : ℂ => ‖z‖ ^ 2) := by fun_prop
  apply Measure.ext_of_Ici
  intro t
  have hcomplement (mu : Measure ℝ) [IsProbabilityMeasure mu] :
      mu (Ici t) = 1 - mu (Iio t) := by
    rw [← compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _), measure_univ]
  rw [hcomplement, hcomplement, Measure.map_apply hf measurableSet_Iio]
  change 1 - complexGaussian 0 1 {z | ‖z‖ ^ 2 < t} = _
  rw [complexGaussian_sqNorm_lt, expMeasure_one_Iio]

theorem exponential_nat_moment (n : ℕ) :
    ∫⁻ x : ℝ, ENNReal.ofReal (x ^ n) ∂expMeasure 1 =
      ENNReal.ofReal (n.factorial : ℝ) := by
  change ∫⁻ x : ℝ, ENNReal.ofReal (x ^ n) ∂volume.withDensity (gammaPDF 1 1) = _
  have hm (a r : ℝ) : Measurable (gammaPDF a r) :=
    (measurable_gammaPDFReal a r).ennreal_ofReal
  rw [lintegral_withDensity_eq_lintegral_mul _ (hm 1 1) (by fun_prop)]
  change (∫⁻ x : ℝ, gammaPDF 1 1 x * ENNReal.ofReal (x ^ n)) = _
  have hpdf (x : ℝ) :
      gammaPDF 1 1 x * ENNReal.ofReal (x ^ n) =
        ENNReal.ofReal (n.factorial : ℝ) * gammaPDF ((n : ℝ) + 1) 1 x := by
    by_cases hx : 0 ≤ x
    · rw [gammaPDF_of_nonneg hx, gammaPDF_of_nonneg hx]
      simp only [Real.one_rpow, Real.Gamma_one, div_one, sub_self,
        Real.rpow_zero, one_mul, Real.Gamma_nat_eq_factorial,
        add_sub_cancel_right, Real.rpow_natCast]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hf : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      field_simp
    · rw [gammaPDF_of_neg (not_le.mp hx), gammaPDF_of_neg (not_le.mp hx)]
      simp
  simp_rw [hpdf]
  rw [lintegral_const_mul _ (hm _ _),
    lintegral_gammaPDF_eq_one (by positivity) (by norm_num), mul_one]

theorem complexGaussian_even_moment (n : ℕ) :
    ∫⁻ z : ℂ, ENNReal.ofReal (‖z‖ ^ (2 * n)) ∂complexGaussian 0 1 =
      ENNReal.ofReal (n.factorial : ℝ) := by
  have hf : Measurable (fun z : ℂ => ‖z‖ ^ 2) := by fun_prop
  calc
    _ = ∫⁻ x : ℝ, ENNReal.ofReal (x ^ n)
        ∂(complexGaussian 0 1).map (fun z : ℂ => ‖z‖ ^ 2) := by
      rw [lintegral_map (by fun_prop) hf]
      simp only [← pow_mul]
    _ = _ := by rw [complexGaussian_sqNorm_exponential_law, exponential_nat_moment]

theorem complexGaussian_second_moment :
    ∫⁻ z : ℂ, ENNReal.ofReal (‖z‖ ^ 2) ∂complexGaussian 0 1 = 1 := by
  simpa using complexGaussian_even_moment 1

theorem complexGaussian_fourth_moment :
    ∫⁻ z : ℂ, ENNReal.ofReal (‖z‖ ^ 4) ∂complexGaussian 0 1 = 2 := by
  simpa using complexGaussian_even_moment 2

#print axioms expMeasure_one_Iio
#print axioms complexGaussian_sqNorm_exponential_law
#print axioms exponential_nat_moment
#print axioms complexGaussian_even_moment
#print axioms complexGaussian_second_moment
#print axioms complexGaussian_fourth_moment
end SchurFormal.Gaussian
