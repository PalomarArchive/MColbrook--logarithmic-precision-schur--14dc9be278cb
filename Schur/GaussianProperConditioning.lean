module
public import Schur.GaussianConditioning
public import Schur.GaussianProperVectors
public section
namespace SchurFormal.Gaussian
open MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def rowScaleEquiv (n : ℕ) (c : ℝ) (hc : c ≠ 0) :
    (Fin n → EuclideanSpace ℂ (Fin n)) ≃ᵐ (Fin n → EuclideanSpace ℂ (Fin n)) where
  toFun := fun rows i => (c : ℂ) • rows i
  invFun := fun rows i => ((c⁻¹ : ℝ) : ℂ) • rows i
  left_inv := by
    intro rows
    funext i
    simp only [smul_smul,← Complex.ofReal_mul,inv_mul_cancel₀ hc,Complex.ofReal_one,one_smul]
  right_inv := by
    intro rows
    funext i
    simp only [smul_smul,← Complex.ofReal_mul,mul_inv_cancel₀ hc,Complex.ofReal_one,one_smul]
  measurable_toFun := by
    change Measurable (fun rows : Fin n → EuclideanSpace ℂ (Fin n) =>
      fun i : Fin n => (c : ℂ) • rows i)
    fun_prop
  measurable_invFun := by
    change Measurable (fun rows : Fin n → EuclideanSpace ℂ (Fin n) =>
      fun i : Fin n => ((c⁻¹ : ℝ) : ℂ) • rows i)
    fun_prop

theorem properRows_scaled_stdGaussian (n : ℕ) :
    (Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n)))).map
      (rowScaleEquiv n (Real.sqrt 2)⁻¹ (by positivity)) =
        Measure.pi (fun _ : Fin n => properVectorGaussian n) := by
  have h := Measure.pi_map_pi
    (μ := fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n)))
    (f := fun _ : Fin n => fun x => ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • x))
    (fun _ => (show Measurable (fun x : EuclideanSpace ℂ (Fin n) =>
      ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • x)) by fun_prop).aemeasurable)
  simp_rw [← properVectorGaussian_scaled n] at h
  exact h

theorem matrixFromRows_scaled {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma c : ℝ) (hc : c ≠ 0)
    (rows : Fin n → EuclideanSpace ℂ (Fin n)) :
    matrixFromRows A sigma (rowScaleEquiv n c hc rows) =
      matrixFromRows A (sigma*c) rows := by
  ext i j
  simp [matrixFromRows,rowScaleEquiv,Complex.ofReal_mul,mul_assoc]

theorem normalizedGaussian_sigma (n : ℕ) (gamma : ℝ) :
    (gamma/Real.sqrt (n : ℝ))*(Real.sqrt 2)⁻¹ =
      gamma/Real.sqrt (2*(n : ℝ)) := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem properGaussianRows_conditioning_tail {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (gamma t : ℝ)
    (hgamma : 0 < gamma) (ht : 0 < t) :
    (Measure.pi (fun _ : Fin n => properVectorGaussian n))
      {rows | spectralNorm (matrixFromRows A (gamma/Real.sqrt (n : ℝ)) rows) ≤ 2 ∧
        ¬ HasConditionedSimpleBasis (matrixFromRows A (gamma/Real.sqrt (n : ℝ)) rows) t} ≤
      ENNReal.ofReal (9*(n : ℝ)^3/(gamma^2*t^2)) := by
  rw [← properRows_scaled_stdGaussian n,MeasurableEquiv.map_apply]
  have h := gaussianRows_conditioning_tail hn A gamma t hgamma ht
  have heq :
      (rowScaleEquiv n (Real.sqrt 2)⁻¹ (by positivity)) ⁻¹'
        {rows | spectralNorm (matrixFromRows A (gamma/Real.sqrt (n : ℝ)) rows) ≤ 2 ∧
          ¬ HasConditionedSimpleBasis (matrixFromRows A (gamma/Real.sqrt (n : ℝ)) rows) t} =
        {rows | spectralNorm (matrixFromRows A (gamma/Real.sqrt (2*(n : ℝ))) rows) ≤ 2 ∧
          ¬ HasConditionedSimpleBasis (matrixFromRows A (gamma/Real.sqrt (2*(n : ℝ))) rows) t} := by
    ext rows
    simp only [Set.mem_preimage,Set.mem_setOf_eq,matrixFromRows_scaled,normalizedGaussian_sigma]
  rw [heq]
  exact h

end SchurFormal.Gaussian
