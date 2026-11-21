module

public import Schur.SpectralNorm
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Tactic

/-! Exact complex Householder reflections, including the zero-column branch.
The isometry construction and its reflection formula are reused from
Mathlib.Analysis.InnerProductSpace.Projection.Reflection. No rounded QR
backward-error estimate is assumed or established in this module. -/

public section

namespace SchurFormal

open scoped ComplexConjugate

@[expose] noncomputable def householderPhase (z : ℂ) : ℂ :=
  if z = 0 then 1 else z / (‖z‖ : ℂ)

theorem householderPhase_zero : householderPhase 0 = 1 := by
  simp [householderPhase]

theorem householderPhase_norm (z : ℂ) : ‖householderPhase z‖ = 1 := by
  by_cases hz : z = 0
  · simp [householderPhase, hz]
  · simp [householderPhase, hz, Complex.norm_real,
      norm_ne_zero_iff.mpr hz]

theorem householderPhase_mul_norm (z : ℂ) :
    householderPhase z * (‖z‖ : ℂ) = z := by
  by_cases hz : z = 0
  · simp [householderPhase, hz]
  · dsimp [householderPhase]
    rw [ite_eq_right hz]
    exact div_mul_cancel₀ z (by exact_mod_cast norm_ne_zero_iff.mpr hz)

theorem conj_householderPhase_mul (z : ℂ) :
    conj (householderPhase z) * z = (‖z‖ : ℂ) := by
  calc
    _ = conj (householderPhase z) * (householderPhase z * (‖z‖ : ℂ)) := by
      rw [householderPhase_mul_norm]
    _ = (conj (householderPhase z) * householderPhase z) * (‖z‖ : ℂ) := by ring
    _ = _ := by rw [Complex.conj_mul', householderPhase_norm]; simp

theorem conj_mul_householderPhase (z : ℂ) :
    conj z * householderPhase z = (‖z‖ : ℂ) := by
  have h := congrArg conj (conj_householderPhase_mul z)
  simpa [map_mul, mul_comm] using h

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

local notation "⟪" x ", " y "⟫" => inner ℂ x y

/-- The full-space reflection is defined for zero normal vectors as well. -/
@[expose] noncomputable def exactHouseholder (v : E) : E ≃ₗᵢ[ℂ] E :=
  (ℂ ∙ v)ᗮ.reflection

theorem exactHouseholder_zero (x : E) : exactHouseholder (0 : E) x = x := by
  apply Submodule.reflection_mem_subspace_eq_self
  simp

theorem exactHouseholder_involutive (v x : E) :
    exactHouseholder v (exactHouseholder v x) = x :=
  Submodule.reflection_reflection _ _

theorem exactHouseholder_preserves_norm (v x : E) :
    ‖exactHouseholder v x‖ = ‖x‖ :=
  (exactHouseholder v).norm_map x

theorem exactHouseholder_formula (v x : E) :
    exactHouseholder v x =
      x - (2 * (⟪v, x⟫ / (‖v‖ : ℂ) ^ 2)) • v := by
  rw [exactHouseholder, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply]
  simp only [mul_smul, two_smul]
  abel_nf
  ac_rfl

theorem exactHouseholder_unit_formula (w x : E) (hw : ‖w‖ = 1) :
    exactHouseholder w x = x - (2 * ⟪w, x⟫) • w := by
  simp [exactHouseholder_formula, hw]

/-- The phase choice prevents cancellation in the active leading entry. -/
@[expose] noncomputable def householderVector (e x : E) : E :=
  x + (householderPhase ⟪e, x⟫ * (‖x‖ : ℂ)) • e

theorem householderVector_norm_sq (e x : E) (he : ‖e‖ = 1) :
    ‖householderVector e x‖ ^ 2 = 2 * ‖x‖ * (‖x‖ + ‖⟪e, x⟫‖) := by
  have hinner : ⟪x, (householderPhase ⟪e, x⟫ * (‖x‖ : ℂ)) • e⟫ =
      ((‖⟪e, x⟫‖ * ‖x‖ : ℝ) : ℂ) := by
    have hsym : ⟪x, e⟫ = conj ⟪e, x⟫ := (inner_conj_symm x e).symm
    rw [inner_smul_right, hsym]
    rw [show householderPhase ⟪e, x⟫ * (‖x‖ : ℂ) * conj ⟪e, x⟫ =
        (conj ⟪e, x⟫ * householderPhase ⟪e, x⟫) * (‖x‖ : ℂ) by ring,
      conj_mul_householderPhase, Complex.ofReal_mul]
  have hn : ‖(householderPhase ⟪e, x⟫ * (‖x‖ : ℂ)) • e‖ = ‖x‖ := by
    simp [norm_smul, householderPhase_norm, he]
  dsimp [householderVector]
  rw [norm_add_sq (𝕜 := ℂ), hinner, hn]
  change ‖x‖ ^ 2 + 2 * (‖⟪e, x⟫‖ * ‖x‖) + ‖x‖ ^ 2 = _
  ring

theorem householderVector_norm_lower (e x : E) (he : ‖e‖ = 1) :
    ‖x‖ ≤ ‖householderVector e x‖ := by
  have hs := householderVector_norm_sq e x he
  have hx := norm_nonneg x
  have ha := norm_nonneg (⟪e, x⟫ : ℂ)
  have hv := norm_nonneg (householderVector e x)
  nlinarith

theorem householderVector_ne_zero (e x : E) (he : ‖e‖ = 1) (hx : x ≠ 0) :
    householderVector e x ≠ 0 := by
  intro hv
  have h := householderVector_norm_lower e x he
  simp only [hv, norm_zero, norm_le_zero_iff] at h
  exact hx h

theorem householderVector_inner (e x : E) :
    ⟪householderVector e x, x⟫ =
      ((‖x‖ * (‖x‖ + ‖⟪e, x⟫‖) : ℝ) : ℂ) := by
  rw [householderVector, inner_add_left, inner_self_eq_norm_sq_to_K,
    inner_smul_left, map_mul, Complex.conj_ofReal]
  rw [show conj (householderPhase ⟪e, x⟫) * (‖x‖ : ℂ) * ⟪e, x⟫ =
      (‖x‖ : ℂ) * (conj (householderPhase ⟪e, x⟫) * ⟪e, x⟫) by ring,
    conj_householderPhase_mul]
  push_cast
  ring_nf
  ac_rfl

theorem exactHouseholder_activeColumn (e x : E) (he : ‖e‖ = 1) :
    exactHouseholder (householderVector e x) x =
      -(householderPhase ⟪e, x⟫ * (‖x‖ : ℂ)) • e := by
  by_cases hx : x = 0
  · simp [hx, householderVector, exactHouseholder_zero]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hv : (‖householderVector e x‖ : ℂ) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.mpr (householderVector_ne_zero e x he hx)
    have hmul : 2 * ⟪householderVector e x, x⟫ =
        (‖householderVector e x‖ : ℂ) ^ 2 := by
      rw [householderVector_inner, ← Complex.ofReal_pow]
      have hr : 2 * (‖x‖ * (‖x‖ + ‖⟪e, x⟫‖)) =
          ‖householderVector e x‖ ^ 2 := by
        nlinarith [householderVector_norm_sq e x he]
      exact_mod_cast hr
    have hc : 2 * (⟪householderVector e x, x⟫ /
        (‖householderVector e x‖ : ℂ) ^ 2) = 1 := by
      rw [← mul_div_assoc, hmul]
      exact div_self (pow_ne_zero 2 hv)
    rw [exactHouseholder_formula, hc, one_smul, householderVector]
    module

@[expose] noncomputable def householderUnitVector (e x : E) : E :=
  ((‖householderVector e x‖ : ℂ)⁻¹) • householderVector e x

theorem householderUnitVector_norm (e x : E) (he : ‖e‖ = 1) (hx : x ≠ 0) :
    ‖householderUnitVector e x‖ = 1 := by
  have hv := norm_ne_zero_iff.mpr (householderVector_ne_zero e x he hx)
  simp [householderUnitVector, norm_smul, hv]

theorem householderUnitVector_same_reflector (e x : E)
    (he : ‖e‖ = 1) (hx : x ≠ 0) :
    exactHouseholder (householderUnitVector e x) =
      exactHouseholder (householderVector e x) := by
  have hv : (‖householderVector e x‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr (householderVector_ne_zero e x he hx)
  dsimp [householderUnitVector, exactHouseholder]
  simp only [Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (inv_ne_zero hv))]

theorem householderUnitVector_activeColumn (e x : E)
    (he : ‖e‖ = 1) (hx : x ≠ 0) :
    exactHouseholder (householderUnitVector e x) x =
      -(householderPhase ⟪e, x⟫ * (‖x‖ : ℂ)) • e := by
  rw [householderUnitVector_same_reflector e x he hx]
  exact exactHouseholder_activeColumn e x he

theorem householderUnitVector_zero (e : E) : householderUnitVector e 0 = 0 := by
  simp [householderUnitVector, householderVector]

theorem householderUnitVector_activeColumn_all (e x : E) (he : ‖e‖ = 1) :
    exactHouseholder (householderUnitVector e x) x =
      -(householderPhase ⟪e, x⟫ * (‖x‖ : ℂ)) • e := by
  by_cases hx : x = 0
  · simp [hx, householderUnitVector_zero, exactHouseholder_zero]
  · exact householderUnitVector_activeColumn e x he hx

theorem exactHouseholder_fixes_perpendicular (v y : E) (hvy : ⟪v, y⟫ = 0) :
    exactHouseholder v y = y := by
  simp [exactHouseholder_formula, hvy]

theorem exactHouseholder_preserves_inner (v x y : E) :
    ⟪exactHouseholder v x, exactHouseholder v y⟫ = ⟪x, y⟫ := by
  exact (exactHouseholder v).inner_map_map x y

end InnerProduct

section Matrix

open WithLp
open scoped Matrix

/-- The full matrix includes an orthonormal completion even when the active
column vanishes. No rank assumption is imposed on the input vector. -/
@[expose] noncomputable def householderMatrix {n : ℕ}
    (v : EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  (exactHouseholder v).toMatrix
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
    (EuclideanSpace.basisFun (Fin n) ℂ).toBasis

theorem householderMatrix_unitary {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    householderMatrix v ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  exact LinearIsometryEquiv.toMatrix_mem_unitaryGroup _ _ _

theorem householderMatrix_mulVec {n : ℕ} (v x : EuclideanSpace ℂ (Fin n)) :
    householderMatrix v *ᵥ ofLp x = ofLp (exactHouseholder v x) := by
  have h := LinearMap.toMatrix_mulVec_repr
      (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin n) ℂ).toBasis
      (exactHouseholder v).toLinearEquiv.toLinearMap x
  ext i
  simpa [householderMatrix, Matrix.mulVec, dotProduct,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr] using congrFun h i

theorem householderMatrix_zero {n : ℕ} :
    householderMatrix (0 : EuclideanSpace ℂ (Fin n)) = 1 := by
  apply Matrix.ext
  intro i j
  have h := congrFun (householderMatrix_mulVec (0 : EuclideanSpace ℂ (Fin n))
    (PiLp.single 2 j (1 : ℂ))) i
  simpa [exactHouseholder_zero, Matrix.one_apply] using h

theorem householderMatrix_involutive {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) :
    householderMatrix v * householderMatrix v = 1 := by
  apply Matrix.ext
  intro i j
  have h := congrFun ((householderMatrix_mulVec v
    (exactHouseholder v (PiLp.single 2 j (1 : ℂ)))).trans
    (congrArg ofLp (exactHouseholder_involutive v (PiLp.single 2 j (1 : ℂ))))) i
  rw [← householderMatrix_mulVec v] at h
  simpa [Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col,
    Matrix.one_apply] using h

end Matrix

end SchurFormal
