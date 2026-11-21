module

public import Schur.Model
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Operator.NNNorm

/-!
# The specified spectral norm and the Euclidean operator norm

The model uses an explicit supremum over complex coordinate vectors. This
module identifies that definition with Mathlib's continuous linear operator
norm. It supplies norm laws for that same definition, without replacing it
by an entrywise or Frobenius norm.
-/

public section

namespace SchurFormal

open WithLp
open scoped Matrix Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

theorem euclideanNorm_eq_norm_toLp {n : ℕ} (x : Fin n → ℂ) :
    euclideanNorm x = ‖(toLp 2 x : EuclideanSpace ℂ (Fin n))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp only [euclideanNorm, Complex.sq_norm]

theorem euclideanNorm_ofLp {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) :
    euclideanNorm (ofLp x) = ‖x‖ := by
  simpa using euclideanNorm_eq_norm_toLp (ofLp x)

/-- The model's unit-ball supremum is the norm of the corresponding
continuous linear map on complex Euclidean space. -/
theorem spectralNorm_eq_opNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    spectralNorm A = ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A‖ := by
  rw [spectralNorm, ← ContinuousLinearMap.sSup_unitClosedBall_eq_norm]
  congr 1
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨toLp 2 x, ?_, ?_⟩
    · simpa only [mem_closedBall_zero_iff, ← euclideanNorm_eq_norm_toLp] using hx
    · change ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A) (toLp 2 x)‖ =
        euclideanNorm (A *ᵥ x)
      rw [Matrix.toEuclideanCLM_toLp, ← euclideanNorm_eq_norm_toLp]
  · rintro ⟨x, hx, rfl⟩
    refine ⟨ofLp x, ?_, ?_⟩
    · rw [euclideanNorm_ofLp]
      exact mem_closedBall_zero_iff.mp hx
    · change ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A) x‖ =
        euclideanNorm (A *ᵥ ofLp x)
      rw [← euclideanNorm_ofLp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A x)]
      rw [Matrix.ofLp_toEuclideanCLM]

/-- The matrix norm here is explicitly the scoped Euclidean operator norm. -/
theorem spectralNorm_eq_l2_opNorm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    spectralNorm A = ‖A‖ := by
  rw [spectralNorm_eq_opNorm, Matrix.l2_opNorm_toEuclideanCLM]

theorem spectralNorm_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ spectralNorm A := by
  rw [spectralNorm_eq_l2_opNorm]
  exact norm_nonneg A

theorem spectralNorm_zero {n : ℕ} :
    spectralNorm (0 : Matrix (Fin n) (Fin n) ℂ) = 0 := by
  simp only [spectralNorm_eq_l2_opNorm, norm_zero]

theorem spectralNorm_eq_zero_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    spectralNorm A = 0 ↔ A = 0 := by
  rw [spectralNorm_eq_l2_opNorm, norm_eq_zero]

theorem spectralNorm_add_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    spectralNorm (A + B) ≤ spectralNorm A + spectralNorm B := by
  simpa only [spectralNorm_eq_l2_opNorm] using norm_add_le A B

theorem spectralNorm_sub_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    spectralNorm (A - B) ≤ spectralNorm A + spectralNorm B := by
  simpa only [spectralNorm_eq_l2_opNorm] using norm_sub_le A B

theorem spectralNorm_mul_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    spectralNorm (A * B) ≤ spectralNorm A * spectralNorm B := by
  simpa only [spectralNorm_eq_l2_opNorm] using Matrix.l2_opNorm_mul A B

theorem spectralNorm_conjTranspose {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    spectralNorm A.conjTranspose = spectralNorm A := by
  simpa only [spectralNorm_eq_l2_opNorm] using Matrix.l2_opNorm_conjTranspose A

theorem spectralNorm_smul {n : ℕ} (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    spectralNorm (c • A) = ‖c‖ * spectralNorm A := by
  simpa only [spectralNorm_eq_l2_opNorm] using norm_smul c A

theorem spectralNorm_one {n : ℕ} [Nonempty (Fin n)] :
    spectralNorm (1 : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  simpa only [spectralNorm_eq_l2_opNorm] using
    (norm_one : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖ = 1)

theorem spectralNorm_unitary_mul {n : ℕ} (U A : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    spectralNorm (U * A) = spectralNorm A := by
  let u : unitary (Matrix (Fin n) (Fin n) ℂ) := ⟨U, hU⟩
  simpa only [spectralNorm_eq_l2_opNorm] using CStarRing.norm_coe_unitary_mul u A

theorem spectralNorm_mul_unitary {n : ℕ} (A U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    spectralNorm (A * U) = spectralNorm A := by
  let u : unitary (Matrix (Fin n) (Fin n) ℂ) := ⟨U, hU⟩
  simpa only [spectralNorm_eq_l2_opNorm] using CStarRing.norm_mul_coe_unitary A u

end SchurFormal
