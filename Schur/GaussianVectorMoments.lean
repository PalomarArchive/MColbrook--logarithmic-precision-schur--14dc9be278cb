module

public import Schur.GaussianMoments
public import Schur.GaussianProperVectors
public import Mathlib.Probability.Independence.Integration

/-! Exact second and fourth norm moments of an actual independent proper
complex Gaussian vector, including dimension zero. -/

public section
namespace SchurFormal.Gaussian
open MeasureTheory ProbabilityTheory
set_option backward.isDefEq.respectTransparency false

theorem properGaussian_coordinate_moment {n : ℕ} (i : Fin n) (k : ℕ) :
    ∫⁻ x : Fin n → ℂ, ENNReal.ofReal (‖x i‖ ^ (2 * k))
      ∂Measure.pi (fun _ : Fin n => complexGaussian 0 1) =
        ENNReal.ofReal (k.factorial : ℝ) := by
  have hm : (Measure.pi (fun _ : Fin n => complexGaussian 0 1)).map
      (fun x => x i) = complexGaussian 0 1 := by
    simpa only [measure_univ, Finset.prod_const_one, one_smul] using
      Measure.pi_map_eval (fun _ : Fin n => complexGaussian 0 1) i
  calc
    _ = ∫⁻ z : ℂ, ENNReal.ofReal (‖z‖ ^ (2 * k))
        ∂(Measure.pi (fun _ : Fin n => complexGaussian 0 1)).map (fun x => x i) :=
      (lintegral_map (by fun_prop) (by fun_prop)).symm
    _ = _ := by rw [hm, complexGaussian_even_moment]

theorem properGaussian_coordinate_mixed_moment {n : ℕ} (i j : Fin n) :
    ∫⁻ x : Fin n → ℂ,
      ENNReal.ofReal (‖x i‖ ^ 2) * ENNReal.ofReal (‖x j‖ ^ 2)
      ∂Measure.pi (fun _ : Fin n => complexGaussian 0 1) =
        if i = j then 2 else 1 := by
  classical
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    have heq (x : Fin n → ℂ) :
        ENNReal.ofReal (‖x i‖ ^ 2) * ENNReal.ofReal (‖x i‖ ^ 2) =
          ENNReal.ofReal (‖x i‖ ^ (2 * 2)) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← pow_add]
    simp_rw [heq]
    simpa using properGaussian_coordinate_moment i 2
  · rw [ite_eq_right hij]
    have hi : iIndepFun
        (fun i (x : Fin n → ℂ) => ENNReal.ofReal (‖x i‖ ^ 2))
        (Measure.pi (fun _ : Fin n => complexGaussian 0 1)) :=
      iIndepFun_pi (fun _ => (by fun_prop : Measurable
        (fun z : ℂ => ENNReal.ofReal (‖z‖ ^ 2))).aemeasurable)
    have hprod := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      (by fun_prop) (by fun_prop) (hi.indepFun hij)
    change (∫⁻ x : Fin n → ℂ,
      ENNReal.ofReal (‖x i‖ ^ 2) * ENNReal.ofReal (‖x j‖ ^ 2)
      ∂Measure.pi (fun _ : Fin n => complexGaussian 0 1)) = _ at hprod
    rw [hprod]
    have hi1 : (∫⁻ x : Fin n → ℂ, ENNReal.ofReal (‖x i‖ ^ 2)
        ∂Measure.pi (fun _ : Fin n => complexGaussian 0 1)) = 1 := by
      simpa only [Nat.mul_one, Nat.factorial_one, Nat.cast_one, ENNReal.ofReal_one]
        using properGaussian_coordinate_moment i 1
    have hj1 : (∫⁻ x : Fin n → ℂ, ENNReal.ofReal (‖x j‖ ^ 2)
        ∂Measure.pi (fun _ : Fin n => complexGaussian 0 1)) = 1 := by
      simpa only [Nat.mul_one, Nat.factorial_one, Nat.cast_one, ENNReal.ofReal_one]
        using properGaussian_coordinate_moment j 1
    rw [hi1, hj1, one_mul]

theorem properGaussian_vector_second_moment (n : ℕ) :
    ∫⁻ x : EuclideanSpace ℂ (Fin n), ENNReal.ofReal (‖x‖ ^ 2)
      ∂properVectorGaussian n = ENNReal.ofReal (n : ℝ) := by
  classical
  rw [properVectorGaussian, lintegral_map (by fun_prop) (by fun_prop)]
  have heq (x : Fin n → ℂ) :
      ENNReal.ofReal (‖WithLp.toLp 2 x‖ ^ 2) =
        ∑ i : Fin n, ENNReal.ofReal (‖x i‖ ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq]
    exact ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)
  simp_rw [heq]
  rw [lintegral_finsetSum _ (fun _ _ => by fun_prop)]
  have hcoord (i : Fin n) :
      (∫⁻ x : Fin n → ℂ, ENNReal.ofReal (‖x i‖ ^ 2)
        ∂Measure.pi (fun _ : Fin n => complexGaussian 0 1)) = 1 := by
    simpa using properGaussian_coordinate_moment i 1
  simp_rw [hcoord]
  simp

theorem properGaussian_vector_fourth_moment (n : ℕ) :
    ∫⁻ x : EuclideanSpace ℂ (Fin n), ENNReal.ofReal (‖x‖ ^ 4)
      ∂properVectorGaussian n = ENNReal.ofReal ((n : ℝ) * (n + 1)) := by
  classical
  rw [properVectorGaussian, lintegral_map (by fun_prop) (by fun_prop)]
  have hr (x : Fin n → ℂ) :
      ‖WithLp.toLp 2 x‖ ^ 4 =
        ∑ i : Fin n, ∑ j : Fin n, ‖x i‖ ^ 2 * ‖x j‖ ^ 2 := by
    calc
      _ = (‖WithLp.toLp 2 x‖ ^ 2) ^ 2 := by ring
      _ = (∑ i : Fin n, ‖x i‖ ^ 2) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]
      _ = _ := by rw [pow_two, Finset.sum_mul_sum]
  have heq (x : Fin n → ℂ) :
      ENNReal.ofReal (‖WithLp.toLp 2 x‖ ^ 4) =
        ∑ i : Fin n, ∑ j : Fin n,
          ENNReal.ofReal (‖x i‖ ^ 2) * ENNReal.ofReal (‖x j‖ ^ 2) := by
    rw [hr, ENNReal.ofReal_sum_of_nonneg
      (fun i hi => Finset.sum_nonneg (fun j hj => mul_nonneg (sq_nonneg _) (sq_nonneg _)))]
    apply Finset.sum_congr rfl
    intro i hi
    rw [ENNReal.ofReal_sum_of_nonneg
      (fun j hj => mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    apply Finset.sum_congr rfl
    intro j hj
    exact ENNReal.ofReal_mul (sq_nonneg _)
  simp_rw [heq]
  rw [lintegral_finsetSum _ (fun _ _ => by fun_prop)]
  have hinner (i : Fin n) :
      (∫⁻ x : Fin n → ℂ, ∑ j : Fin n,
        ENNReal.ofReal (‖x i‖ ^ 2) * ENNReal.ofReal (‖x j‖ ^ 2)
        ∂Measure.pi (fun _ : Fin n => complexGaussian 0 1)) =
      ∑ j : Fin n, ∫⁻ x : Fin n → ℂ,
        ENNReal.ofReal (‖x i‖ ^ 2) * ENNReal.ofReal (‖x j‖ ^ 2)
        ∂Measure.pi (fun _ : Fin n => complexGaussian 0 1) :=
    lintegral_finsetSum _ (fun _ _ => by fun_prop)
  simp_rw [hinner, properGaussian_coordinate_mixed_moment]
  have hite (i j : Fin n) :
      (if i = j then (2 : ENNReal) else 1) = 1 + (if j = i then 1 else 0) := by
    by_cases h : i = j
    · norm_num [h]
    · simp [h, Ne.symm h]
  simp_rw [hite, Finset.sum_add_distrib]
  rw [ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  simp [mul_add]

#print axioms properGaussian_coordinate_moment
#print axioms properGaussian_coordinate_mixed_moment
#print axioms properGaussian_vector_second_moment
#print axioms properGaussian_vector_fourth_moment
end SchurFormal.Gaussian
