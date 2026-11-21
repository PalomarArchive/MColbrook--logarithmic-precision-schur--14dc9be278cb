module
public import Schur.GaussianFixedTarget
public import Schur.GaussianGramDeterminant
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! A measurable inverse-target mass. Its expectation uses the exact Gaussian
Gram moment, while the detector lower bound supplies the factor 384. -/

public section
namespace SchurFormal.Gaussian
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def inverseTargetMass {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (eps : ℝ) : ℝ≥0∞ :=
  (Measure.pi (fun _ : Fin 2 => properVectorGaussian n)) (inverseTargetEvent M eps)

theorem inverseTargetMass_measurable (n : ℕ) (eps : ℝ) :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℂ => inverseTargetMass M eps) := by
  exact measurable_measure_prodMk_left (inverseTargetEvent_joint_measurable n eps)

theorem expected_inverseTargetMass {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma eps : ℝ)
    (hsigma : sigma ≠ 0) (heps : 0 ≤ eps) :
    (∫⁻ rows, inverseTargetMass (matrixFromRows A sigma rows) eps
      ∂Measure.pi (fun _ : Fin n => properVectorGaussian n)) ≤
      ENNReal.ofReal (eps ^ 8 * (n : ℝ) ^ 4 / (24 * sigma ^ 8)) := by
  let mu := Measure.pi (fun _ : Fin n => properVectorGaussian n)
  let nu := Measure.pi (fun _ : Fin 2 => properVectorGaussian n)
  let S : Set ((Fin n → EuclideanSpace ℂ (Fin n)) ×
      (Fin 2 → EuclideanSpace ℂ (Fin n))) :=
    {p | p.2 ∈ inverseTargetEvent (matrixFromRows A sigma p.1) eps}
  have hmap : Measurable (fun p :
      (Fin n → EuclideanSpace ℂ (Fin n)) × (Fin 2 → EuclideanSpace ℂ (Fin n)) =>
      (matrixFromRows A sigma p.1, p.2)) :=
    ((measurable_matrixFromRows A sigma).comp measurable_fst).prodMk measurable_snd
  have hS : MeasurableSet S := by
    have hh := (inverseTargetEvent_joint_measurable n eps).preimage hmap
    simpa only [Set.preimage_ofPred_eq, S] using hh
  have hs8 : 0 < sigma ^ 8 := by positivity
  have hc : 0 ≤ eps ^ 8 / (24 * sigma ^ 8) := by positivity
  calc
    _ = (mu.prod nu) S := (Measure.prod_apply hS).symm
    _ = ∫⁻ cols, mu ((fun rows => (rows, cols)) ⁻¹' S) ∂nu :=
      Measure.prod_apply_symm hS
    _ ≤ ∫⁻ cols, ENNReal.ofReal
        (eps ^ 8 * ‖(twoColumnGram cols).det‖ ^ 2 / (24 * sigma ^ 8)) ∂nu :=
      lintegral_mono (fun cols => properGaussian_fixed_target_tail A cols sigma eps hsigma heps)
    _ = ENNReal.ofReal (eps ^ 8 / (24 * sigma ^ 8)) *
        ∫⁻ cols, ENNReal.ofReal (‖(twoColumnGram cols).det‖ ^ 2) ∂nu := by
      have hf (cols : Fin 2 → EuclideanSpace ℂ (Fin n)) :
          ENNReal.ofReal (eps ^ 8 * ‖(twoColumnGram cols).det‖ ^ 2 / (24 * sigma ^ 8)) =
          ENNReal.ofReal (eps ^ 8 / (24 * sigma ^ 8)) *
            ENNReal.ofReal (‖(twoColumnGram cols).det‖ ^ 2) := by
        rw [← ENNReal.ofReal_mul hc]
        congr 1
        ring
      simp_rw [hf]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (eps ^ 8 / (24 * sigma ^ 8)) * ENNReal.ofReal ((n : ℝ) ^ 4) :=
      by
        gcongr
        exact properGaussian_targetGram_det_square_moment_le n
    _ = _ := by
      rw [← ENNReal.ofReal_mul hc]
      congr 1
      ring

theorem inverseTargetMass_tail {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma eps : ℝ)
    (hsigma : sigma ≠ 0) (heps : 0 ≤ eps) :
    (Measure.pi (fun _ : Fin n => properVectorGaussian n))
      {rows | ENNReal.ofReal (1 / 384 : ℝ) ≤
        inverseTargetMass (matrixFromRows A sigma rows) eps} ≤
      ENNReal.ofReal (16 * (n : ℝ) ^ 4 * eps ^ 8 / sigma ^ 8) := by
  have hm := (inverseTargetMass_measurable n eps).comp (measurable_matrixFromRows A sigma)
  have hc0 : ENNReal.ofReal (1 / 384 : ℝ) ≠ 0 := by norm_num
  calc
    _ ≤ (∫⁻ rows, inverseTargetMass (matrixFromRows A sigma rows) eps
        ∂Measure.pi (fun _ : Fin n => properVectorGaussian n)) /
        ENNReal.ofReal (1 / 384 : ℝ) :=
      meas_ge_le_lintegral_div hm.aemeasurable hc0 ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (eps ^ 8 * (n : ℝ) ^ 4 / (24 * sigma ^ 8)) /
        ENNReal.ofReal (1 / 384 : ℝ) := by
      gcongr
      exact expected_inverseTargetMass A sigma eps hsigma heps
    _ = _ := by
      rw [← ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 1 / 384)]
      congr 1
      ring

#print axioms inverseTargetMass_measurable
#print axioms expected_inverseTargetMass
#print axioms inverseTargetMass_tail
end SchurFormal.Gaussian
