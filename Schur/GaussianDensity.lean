module

public import Schur.GaussianScaling
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.PolarCoord

/-! Exact centred complex density for the Box--Muller distribution bridge. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

theorem measurableEquiv_map_withDensity {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (e : α ≃ᵐ β) (mu : Measure α) (f : β → ℝ≥0∞)
    (hf : Measurable f) :
    (mu.withDensity (fun x => f (e x))).map e = (mu.map e).withDensity f := by
  ext s hs
  rw [MeasurableEquiv.map_apply, withDensity_apply _ (hs.preimage e.measurable),
    withDensity_apply _ hs, ← lintegral_indicator (hs.preimage e.measurable),
    ← lintegral_indicator hs, lintegral_map (hf.indicator hs) e.measurable]
  apply lintegral_congr
  intro x
  by_cases hx : e x ∈ s <;> simp [hx]

theorem gaussianPDFReal_half (t : ℝ) :
    gaussianPDFReal 0 (1 / 2) t = (Real.sqrt Real.pi)⁻¹ * Real.exp (-t ^ 2) := by
  simp only [gaussianPDFReal, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat, sub_zero]
  rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring]
  norm_num

theorem gaussianPDFReal_half_product (x y : ℝ) :
    gaussianPDFReal 0 (1 / 2) x * gaussianPDFReal 0 (1 / 2) y =
      Real.pi⁻¹ * Real.exp (-(x ^ 2 + y ^ 2)) := by
  rw [gaussianPDFReal_half, gaussianPDFReal_half]
  have hsqrt : (Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi)⁻¹ = Real.pi⁻¹ := by
    rw [← mul_inv_rev, ← pow_two, Real.sq_sqrt Real.pi_pos.le]
  calc
    _ = ((Real.sqrt Real.pi)⁻¹ * (Real.sqrt Real.pi)⁻¹) *
        (Real.exp (-x ^ 2) * Real.exp (-y ^ 2)) := by ring
    _ = Real.pi⁻¹ * Real.exp (-(x ^ 2 + y ^ 2)) := by
      rw [hsqrt, ← Real.exp_add]
      congr 2
      ring

theorem complexGaussian_zero_one_density :
    complexGaussian 0 1 = (volume : Measure ℂ).withDensity
      (fun z => ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2))) := by
  let f : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (Real.pi⁻¹ * Real.exp (-‖z‖ ^ 2))
  let e := Complex.measurableEquivRealProd.symm
  have hf : Measurable f := by fun_prop
  have hprod : (gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2)) =
      (volume : Measure (ℝ × ℝ)).withDensity (fun p => f (e p)) := by
    rw [gaussianReal_of_var_ne_zero 0 (by norm_num : (1 / 2 : ℝ≥0) ≠ 0),
      prod_withDensity (by fun_prop) (by fun_prop)]
    apply withDensity_congr_ae
    apply ae_of_all
    intro p
    simp only [gaussianPDF_def]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 (1 / 2) p.1),
      gaussianPDFReal_half_product]
    dsimp [f, e]
    congr 2
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp
    ring
  change ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))).map e =
    (volume : Measure ℂ).withDensity f
  rw [hprod, measurableEquiv_map_withDensity e _ f hf,
    Complex.volume_preserving_equiv_real_prod.symm.map_eq]

#print axioms measurableEquiv_map_withDensity
#print axioms gaussianPDFReal_half
#print axioms gaussianPDFReal_half_product
#print axioms complexGaussian_zero_one_density

end SchurFormal.Gaussian
