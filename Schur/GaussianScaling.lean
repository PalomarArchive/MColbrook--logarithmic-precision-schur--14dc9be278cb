module

public import Schur.GaussianCoordinates

/-! Explicit real scaling of actual scalar and vector Gaussian measures.
This connects variance-one complex coordinates with the real-standard convention. -/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

theorem gaussianReal_map_mul (mu : ℝ) (v : ℝ≥0) (c : ℝ) :
    (gaussianReal mu v).map (fun x => c * x) =
      gaussianReal (c * mu) (NNReal.mk (c ^ 2) (sq_nonneg c) * v) := by
  have hid : HasLaw (id : ℝ → ℝ) (gaussianReal mu v) (gaussianReal mu v) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  simpa only [id_eq] using (gaussianReal_const_mul hid c).map_eq

theorem complexGaussian_map_real_mul (mu : ℂ) (v : ℝ≥0) (c : ℝ) :
    (complexGaussian mu v).map (fun z => (c : ℂ) * z) =
      complexGaussian ((c : ℂ) * mu) (NNReal.mk (c ^ 2) (sq_nonneg c) * v) := by
  unfold complexGaussian
  rw [Measure.map_map (by fun_prop) Complex.measurableEquivRealProd.symm.measurable]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero, mul_div_assoc]
  rw [← gaussianReal_map_mul mu.re (v / 2) c, ← gaussianReal_map_mul mu.im (v / 2) c,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map Complex.measurableEquivRealProd.symm.measurable (by fun_prop)]
  congr 1
  funext p
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

theorem complexGaussian_scale_sqrtHalf :
    (stdGaussian ℂ).map (fun z => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * z) =
      complexGaussian 0 1 := by
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hv : NNReal.mk (c ^ 2) (sq_nonneg c) * 2 = 1 := by
    apply NNReal.coe_injective
    change c ^ 2 * 2 = 1
    dsimp [c]
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h := complexGaussian_map_real_mul 0 2 c
  rw [complexGaussian_two_eq_stdGaussian] at h
  simpa only [mul_zero, hv] using h

theorem complexGaussian_one_pi {n : ℕ} :
    (Measure.pi (fun _ : Fin n => complexGaussian 0 1)).map (WithLp.toLp 2) =
      (stdGaussian (EuclideanSpace ℂ (Fin n))).map
        (fun x => ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • x)) := by
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hscalar : (stdGaussian ℂ).map (fun z => (c : ℂ) * z) = complexGaussian 0 1 :=
    complexGaussian_scale_sqrtHalf
  have hpi := Measure.pi_map_pi
    (μ := fun _ : Fin n => stdGaussian ℂ) (f := fun _ : Fin n => fun z => (c : ℂ) * z)
    (fun _ => (show Measurable (fun z : ℂ => (c : ℂ) * z) by fun_prop).aemeasurable)
  simp only [hscalar] at hpi
  have hto : Measurable (WithLp.toLp 2 : (Fin n → ℂ) → EuclideanSpace ℂ (Fin n)) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℂ)).measurable
  have hcoord : Measurable (fun x : Fin n → ℂ => fun i => (c : ℂ) * x i) := by fun_prop
  have hscale : Measurable (fun x : EuclideanSpace ℂ (Fin n) => (c : ℂ) • x) := by fun_prop
  change (Measure.pi (fun _ : Fin n => complexGaussian 0 1)).map (WithLp.toLp 2) =
    (stdGaussian (EuclideanSpace ℂ (Fin n))).map (fun x => (c : ℂ) • x)
  rw [← stdGaussian_complex_pi, ← hpi,
    Measure.map_map hto hcoord, Measure.map_map hscale hto]
  congr 1

#print axioms gaussianReal_map_mul
#print axioms complexGaussian_map_real_mul
#print axioms complexGaussian_scale_sqrtHalf
#print axioms complexGaussian_one_pi

end SchurFormal.Gaussian
