module

public import Schur.GaussianScaling
public import Schur.GaussianRadial

public section
namespace SchurFormal.Gaussian
open scoped InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

abbrev DetectorSpace := EuclideanSpace ℂ (Fin 2)

theorem detector_young (x y : ℂ) :
    (2 / 3 : ℝ) * ‖x‖ ^ 2 - 2 * ‖y‖ ^ 2 ≤ ‖x + y‖ ^ 2 := by
  have ht : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by
    calc
      ‖x‖ = ‖(x + y) - y‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖x + y‖ + ‖y‖ := norm_sub_le _ _
  have hp := mul_nonneg (sub_nonneg.mpr ht)
    (add_nonneg (norm_nonneg x) (add_nonneg (norm_nonneg (x + y)) (norm_nonneg y)))
  nlinarith [sq_nonneg (‖x + y‖ - 2 * ‖y‖)]

theorem detector_triangular_lower (x y : DetectorSpace)
    (hx : (3 : ℝ) ≤ ‖x‖ ^ 2) (hx1 : x.ofLp 1 = 0)
    (hy0 : ‖y.ofLp 0‖ ^ 2 ≤ (1 / 2 : ℝ)) (hy1 : (3 : ℝ) ≤ ‖y.ofLp 1‖ ^ 2)
    (v : DetectorSpace) :
    Real.sqrt 2 * ‖v‖ ≤ ‖v.ofLp 0 • x + v.ofLp 1 • y‖ := by
  have hx' : (3 : ℝ) ≤ ‖x.ofLp 0‖ ^ 2 := by
    simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx1] using hx
  have hn := EuclideanSpace.norm_sq_eq (v.ofLp 0 • x + v.ofLp 1 • y)
  simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, hx1, smul_eq_mul,
    mul_zero, zero_add] at hn
  have hv := EuclideanSpace.norm_sq_eq v
  simp only [Fin.sum_univ_two] at hv
  have hyoung := detector_young (v.ofLp 0 * x.ofLp 0) (v.ofLp 1 * y.ofLp 0)
  rw [norm_mul, norm_mul, mul_pow, mul_pow] at hyoung
  have hfirst := mul_nonneg (sq_nonneg ‖v.ofLp 0‖) (sub_nonneg.mpr hx')
  have hsecond := mul_nonneg (sq_nonneg ‖v.ofLp 1‖)
    (show 0 ≤ ‖y.ofLp 1‖ ^ 2 - 2 * ‖y.ofLp 0‖ ^ 2 - 2 by linarith)
  have hsq : (Real.sqrt 2 * ‖v‖) ^ 2 ≤ ‖v.ofLp 0 • x + v.ofLp 1 • y‖ ^ 2 := by
    rw [norm_mul, mul_pow] at hn
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    nlinarith
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq

theorem detector_frame_exists (x : DetectorSpace) (hx : x ≠ 0) :
    ∃ U : DetectorSpace ≃ₗᵢ[ℂ] DetectorSpace,
      (U x).ofLp 0 = (‖x‖ : ℂ) ∧ (U x).ofLp 1 = 0 := by
  classical
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : DetectorSpace := (‖x‖⁻¹ : ℂ) • x
  have hu : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hn.le, inv_mul_cancel₀ hn.ne']
  have hxu : (‖x‖ : ℂ) • u = x := by
    apply WithLp.ofLp_injective
    funext i
    have hnC : (‖x‖ : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    change (‖x‖ : ℂ) * ((‖x‖ : ℂ)⁻¹ * x.ofLp i) = x.ofLp i
    rw [← mul_assoc, mul_inv_cancel₀ hnC, one_mul]
  let f : Fin 2 → DetectorSpace := fun _ => u
  have ho : Orthonormal ℂ (({0} : Set (Fin 2)).domRestrict f) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : (i : Fin 2) = (0 : Fin 2) := Set.mem_singleton_iff.mp i.property
    have hj : (j : Fin 2) = (0 : Fin 2) := Set.mem_singleton_iff.mp j.property
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    simp only [hij, ite_true]
    exact inner_self_eq_one_of_norm_eq_one hu
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℂ DetectorSpace = Fintype.card (Fin 2))
  have hb0 : b 0 = u := hb 0 (by simp)
  let U := b.repr
  have hU : U x = (‖x‖ : ℂ) • EuclideanSpace.single 0 1 := by
    calc
      U x = U ((‖x‖ : ℂ) • u) := congrArg U hxu.symm
      _ = (‖x‖ : ℂ) • U (b 0) := by rw [hb0, map_smul]
      _ = _ := by simp [U]
  refine ⟨U, ?_, ?_⟩
  · rw [hU]
    simp
  · rw [hU]
    simp

end SchurFormal.Gaussian
