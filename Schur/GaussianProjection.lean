module

public import Schur.GaussianScalar

/-! Gaussian projections with the actual variance determined by vector length.
These results will supply the projector-range small-ball estimate. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SchurFormal.Gaussian

theorem stdGaussian_affine_inner_smallBall_general {n : ℕ}
    (u : EuclideanSpace ℂ (Fin n)) (hu : u ≠ 0) (a : ℂ)
    (sigma : ℝ) (hsigma : 0 < sigma) (r : ℝ) (hr : 0 ≤ r) :
    (stdGaussian (EuclideanSpace ℂ (Fin n)))
      {x | ‖a + (sigma : ℂ) * inner ℂ u x‖ < r} ≤
      ENNReal.ofReal (r ^ 2 / (2 * sigma ^ 2 * ‖u‖ ^ 2)) := by
  have hn : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hnC : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let u0 := (‖u‖⁻¹ : ℂ) • u
  have hu0 : ‖u0‖ = 1 := by
    dsimp [u0]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hn.le, inv_mul_cancel₀ hn.ne']
  have heq : (‖u‖ : ℂ) • u0 = u := by
    apply WithLp.ofLp_injective
    funext i
    change (‖u‖ : ℂ) * ((‖u‖ : ℂ)⁻¹ * u.ofLp i) = u.ofLp i
    rw [← mul_assoc, mul_inv_cancel₀ hnC, one_mul]
  have hinner (x : EuclideanSpace ℂ (Fin n)) :
      inner ℂ u x = (‖u‖ : ℂ) * inner ℂ u0 x := by
    calc
      _ = inner ℂ ((‖u‖ : ℂ) • u0) x := by rw [heq]
      _ = _ := by rw [inner_smul_left]; simp
  have h := stdGaussian_affine_inner_smallBall u0 hu0 a (sigma * ‖u‖)
    (mul_pos hsigma hn) r hr
  have hset : {x : EuclideanSpace ℂ (Fin n) | ‖a + (sigma : ℂ) * inner ℂ u x‖ < r} =
      {x | ‖a + ((sigma * ‖u‖ : ℝ) : ℂ) * inner ℂ u0 x‖ < r} := by
    ext x
    change (‖a + (sigma : ℂ) * inner ℂ u x‖ < r) ↔
      (‖a + ((sigma * ‖u‖ : ℝ) : ℂ) * inner ℂ u0 x‖ < r)
    rw [hinner]
    push_cast
    rw [mul_assoc]
  rw [hset]
  convert h using 1
  congr 1
  ring

theorem stdGaussian_affine_inner_smallBall_of_one_le_norm {n : ℕ}
    (u : EuclideanSpace ℂ (Fin n)) (hu : 1 ≤ ‖u‖) (a : ℂ)
    (sigma : ℝ) (hsigma : 0 < sigma) (r : ℝ) (hr : 0 ≤ r) :
    (stdGaussian (EuclideanSpace ℂ (Fin n)))
      {x | ‖a + (sigma : ℂ) * inner ℂ u x‖ < r} ≤
      ENNReal.ofReal (r ^ 2 / (2 * sigma ^ 2)) := by
  have hn : 0 < ‖u‖ := lt_of_lt_of_le (by norm_num) hu
  have h := stdGaussian_affine_inner_smallBall_general u (norm_pos_iff.mp hn)
    a sigma hsigma r hr
  refine h.trans (ENNReal.ofReal_mono ?_)
  have hden : 2 * sigma ^ 2 ≤ 2 * sigma ^ 2 * ‖u‖ ^ 2 := by
    have hsq : 1 ≤ ‖u‖ ^ 2 := one_le_pow₀ hu
    nlinarith [sq_nonneg sigma]
  exact div_le_div_of_nonneg_left (sq_nonneg r) (by positivity) hden

#print axioms stdGaussian_affine_inner_smallBall_general
#print axioms stdGaussian_affine_inner_smallBall_of_one_le_norm

end SchurFormal.Gaussian
