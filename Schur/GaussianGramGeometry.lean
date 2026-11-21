module

public import Schur.GaussianProperVectors

/-! Exact orthonormal coordinates for a fixed nonzero vector and the
two-column Gram determinant. Frame choices are made for each fixed vector. -/

public section
namespace SchurFormal.Gaussian
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false

@[expose] def gaussianTailIsometry (m : ℕ) :
    EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (m + 1)) where
  toFun x := WithLp.toLp 2 (Fin.cases 0 x.ofLp)
  map_add' x y := by
    apply WithLp.ofLp_injective
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rfl
  map_smul' c x := by
    apply WithLp.ofLp_injective
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · rfl
  norm_map' x := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_succ]

theorem gaussianTailIsometry_adjoint (m : ℕ)
    (y : EuclideanSpace ℂ (Fin (m + 1))) :
    (gaussianTailIsometry m).toContinuousLinearMap.adjoint y =
      WithLp.toLp 2 (fun i : Fin m => y.ofLp i.succ) := by
  apply ext_inner_left ℂ
  intro q
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp [gaussianTailIsometry, PiLp.inner_apply, Fin.sum_univ_succ]

theorem gaussian_unitary_frame_exists {m : ℕ}
    (x : EuclideanSpace ℂ (Fin (m + 1))) (hx : x ≠ 0) :
    ∃ U : EuclideanSpace ℂ (Fin (m + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (m + 1)),
      U x = (‖x‖ : ℂ) • EuclideanSpace.single 0 1 := by
  classical
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : EuclideanSpace ℂ (Fin (m + 1)) := (‖x‖⁻¹ : ℂ) • x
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
  let f : Fin (m + 1) → EuclideanSpace ℂ (Fin (m + 1)) := fun _ => u
  have ho : Orthonormal ℂ (({0} : Set (Fin (m + 1))).domRestrict f) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : (i : Fin (m + 1)) = 0 := Set.mem_singleton_iff.mp i.property
    have hj : (j : Fin (m + 1)) = 0 := Set.mem_singleton_iff.mp j.property
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    simp only [hij, ite_true]
    exact inner_self_eq_one_of_norm_eq_one hu
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℂ (EuclideanSpace ℂ (Fin (m + 1))) =
      Fintype.card (Fin (m + 1)))
  have hb0 : b 0 = u := hb 0 (by simp)
  refine ⟨b.repr, ?_⟩
  calc
    b.repr x = b.repr ((‖x‖ : ℂ) • u) := congrArg b.repr hxu.symm
    _ = (‖x‖ : ℂ) • b.repr (b 0) := by rw [hb0, map_smul]
    _ = _ := by simp

@[expose] noncomputable def gaussianGramArea {n : ℕ}
    (x y : EuclideanSpace ℂ (Fin n)) : ℝ :=
  ‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖inner ℂ x y‖ ^ 2

theorem gaussianGramArea_rotated {m : ℕ}
    (x y : EuclideanSpace ℂ (Fin (m + 1)))
    (U : EuclideanSpace ℂ (Fin (m + 1)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (m + 1)))
    (hUx : U x = (‖x‖ : ℂ) • EuclideanSpace.single 0 1) :
    gaussianGramArea x y = ‖x‖ ^ 2 *
      ‖(gaussianTailIsometry m).toContinuousLinearMap.adjoint (U y)‖ ^ 2 := by
  have hi : ‖inner ℂ x y‖ ^ 2 = ‖x‖ ^ 2 * ‖(U y).ofLp 0‖ ^ 2 := by
    rw [← U.inner_map_map x y, hUx, inner_smul_left, EuclideanSpace.inner_single_left]
    simp [mul_pow]
  have hy : ‖y‖ ^ 2 = ‖(U y).ofLp 0‖ ^ 2 +
      ‖(gaussianTailIsometry m).toContinuousLinearMap.adjoint (U y)‖ ^ 2 := by
    rw [← U.norm_map y, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ,
      gaussianTailIsometry_adjoint, EuclideanSpace.norm_sq_eq]
  unfold gaussianGramArea
  rw [hi, hy]
  ring

#print axioms gaussianTailIsometry_adjoint
#print axioms gaussian_unitary_frame_exists
#print axioms gaussianGramArea_rotated
end SchurFormal.Gaussian
