module

public import Schur.SubspaceGap
public import Schur.ProjectionPolar

/-! A one-sided range angle gives an exact full unitary alignment at the
manuscript's constant. Equal rank is used to derive the reverse angle. -/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace SchurFormal.RangeAlignment

set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def subspaceProjectionMatrix {n : ℕ}
    (U : Submodule ℂ (EuclideanSpace ℂ (Fin n))) : Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm U.starProjection

theorem subspaceProjectionMatrix_map {n : ℕ}
    (U : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (subspaceProjectionMatrix U) = U.starProjection := by
  simp only [subspaceProjectionMatrix, StarAlgEquiv.apply_symm_apply]

theorem subspaceProjectionMatrix_hermitian {n : ℕ}
    (U : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    (subspaceProjectionMatrix U).conjTranspose = subspaceProjectionMatrix U := by
  change star (subspaceProjectionMatrix U) = subspaceProjectionMatrix U
  have ht : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (star (subspaceProjectionMatrix U)) =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (subspaceProjectionMatrix U) := by
    rw [map_star, subspaceProjectionMatrix_map]
    exact isSelfAdjoint_starProjection U
  exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).injective ht

theorem subspaceProjectionMatrix_idempotent {n : ℕ}
    (U : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    subspaceProjectionMatrix U * subspaceProjectionMatrix U = subspaceProjectionMatrix U := by
  have ht : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (subspaceProjectionMatrix U * subspaceProjectionMatrix U) =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (subspaceProjectionMatrix U) := by
    rw [map_mul, subspaceProjectionMatrix_map]
    exact U.isIdempotentElem_starProjection
  exact (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).injective ht

theorem subspaceProjectionMatrix_norm_sub {n : ℕ}
    (U V : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :
    ‖subspaceProjectionMatrix U - subspaceProjectionMatrix V‖ =
      ‖U.starProjection - V.starProjection‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM, map_sub,
    subspaceProjectionMatrix_map, subspaceProjectionMatrix_map]

theorem alignment_budget (theta eta : ℝ) (htheta0 : 0 ≤ theta) (htheta : theta ≤ 1 / 32)
    (heta0 : 0 ≤ eta) (heta : eta ≤ theta + theta / (1 - theta)) :
    eta < 1 ∧ eta + eta ^ 2 ≤ 3 * theta := by
  have hden : 0 < 1 - theta := by linarith
  have hratio : theta / (1 - theta) ≤ 3 * theta / 2 := by
    apply (div_le_iff₀ hden).mpr
    nlinarith
  have hbound : eta ≤ 5 * theta / 2 := by linarith
  have heighth : eta ≤ 1 / 8 := by linarith
  constructor
  · linarith
  · nlinarith [mul_nonneg heta0 (sub_nonneg.mpr heighth)]

theorem matrix_toEuclideanCLM_mul_apply {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (A * B) x =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A
        (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) B x) := by
  rw [map_mul]
  rfl

/-- The full unitary maps the approximate subspace onto the exact one and
has the dimension-free bound required for the discarded block. -/
theorem exists_unitary_range_alignment {n : ℕ}
    (U V : Submodule ℂ (EuclideanSpace ℂ (Fin n)))
    (hdim : Module.finrank ℂ U = Module.finrank ℂ V) (theta : ℝ)
    (htheta0 : 0 ≤ theta) (htheta : theta ≤ 1 / 32)
    (hgap : ∀ x ∈ V, ‖Uᗮ.starProjection x‖ ≤ theta * ‖x‖) :
    ∃ R : Matrix (Fin n) (Fin n) ℂ,
      R ∈ Matrix.unitaryGroup (Fin n) ℂ ∧ ‖R - 1‖ ≤ 3 * theta ∧
      (∀ x ∈ V, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) R x ∈ U) ∧
      (∀ y ∈ U, ∃ x ∈ V, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) R x = y) := by
  let P := subspaceProjectionMatrix U
  let Q := subspaceProjectionMatrix V
  have hPs : P.conjTranspose = P := subspaceProjectionMatrix_hermitian U
  have hQs : Q.conjTranspose = Q := subspaceProjectionMatrix_hermitian V
  have hPP : P * P = P := subspaceProjectionMatrix_idempotent U
  have hQQ : Q * Q = Q := subspaceProjectionMatrix_idempotent V
  have hn : ‖P - Q‖ ≤ theta + theta / (1 - theta) := by
    rw [subspaceProjectionMatrix_norm_sub]
    exact SubspaceGap.equal_dimensional_projection_gap U V hdim theta htheta0 (by linarith) hgap
  have hb := alignment_budget theta ‖P - Q‖ htheta0 htheta (norm_nonneg _) hn
  obtain ⟨R, hR, hRQ, hRn⟩ := ProjectionPolar.exists_unitary_intertwiner P Q hPs hQs hPP hQQ hb.1
  have hMapQ : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) Q = V.starProjection := subspaceProjectionMatrix_map V
  have hMapP : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) P = U.starProjection := subspaceProjectionMatrix_map U
  have hinto : ∀ x ∈ V, Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) R x ∈ U := by
    intro x hx
    apply U.starProjection_eq_self_iff.mp
    have ht := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ =>
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A x) hRQ
    simp only [matrix_toEuclideanCLM_mul_apply, hMapP, hMapQ,
      V.starProjection_eq_self_iff.mpr hx] at ht
    exact ht.symm
  refine ⟨R, hR, hRn.trans hb.2, hinto, ?_⟩
  intro y hy
  let x := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) R.conjTranspose y
  have hdual : Q * R.conjTranspose = R.conjTranspose * P := by
    have ht := congrArg Matrix.conjTranspose hRQ
    simpa only [Matrix.conjTranspose_mul, hPs, hQs] using ht
  have hx : x ∈ V := by
    apply V.starProjection_eq_self_iff.mp
    have ht := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ =>
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A y) hdual
    simp only [matrix_toEuclideanCLM_mul_apply, hMapP, hMapQ,
      U.starProjection_eq_self_iff.mpr hy] at ht
    exact ht
  refine ⟨x, hx, ?_⟩
  change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) R
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) R.conjTranspose y) = y
  rw [← matrix_toEuclideanCLM_mul_apply]
  have hRright : R * R.conjTranspose = 1 := hR.2
  rw [hRright, map_one]
  rfl

end SchurFormal.RangeAlignment
