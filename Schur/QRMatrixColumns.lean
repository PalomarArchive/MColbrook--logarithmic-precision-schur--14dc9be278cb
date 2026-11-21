module

public import Schur.MatrixEntryBounds
public import Mathlib.Tactic

public section

namespace SchurFormal

open WithLp
open scoped Matrix

@[expose] noncomputable def qrColumn {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) : EuclideanSpace ℂ (Fin n) :=
  toLp 2 (A.col j)

theorem qrColumn_norm_le_spectralNorm {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) :
    ‖qrColumn A j‖ ≤ spectralNorm A := by
  let e : Fin n → ℂ := Pi.single j 1
  have he : euclideanNorm e = 1 := by
    rw [euclideanNorm_eq_norm_toLp]
    change ‖(PiLp.single 2 j (1 : ℂ) : EuclideanSpace ℂ (Fin n))‖ = 1
    simp
  have hm := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A).le_opNorm (toLp 2 e)
  have hA : euclideanNorm (A *ᵥ e) ≤ spectralNorm A := by
    simpa only [Matrix.toEuclideanCLM_toLp, ← euclideanNorm_eq_norm_toLp,
      ← spectralNorm_eq_opNorm, he, mul_one] using hm
  have hid : A *ᵥ e = A.col j := by ext i; simp [e]
  rw [hid, euclideanNorm_eq_norm_toLp] at hA
  exact hA

/-- A full column costs one dimension factor, rather than the two factors
needed for a maximum-entry estimate. -/
theorem spectralNorm_le_card_mul_column_bound {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hcolumn : ∀ j, ‖qrColumn A j‖ ≤ M) :
    spectralNorm A ≤ (n : ℝ) * M := by
  rw [spectralNorm_eq_opNorm]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [← euclideanNorm_ofLp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A x),
    Matrix.ofLp_toEuclideanCLM, euclideanNorm_eq_norm_toLp]
  have hid : (toLp 2 (A *ᵥ ofLp x) : EuclideanSpace ℂ (Fin n)) =
      ∑ j, x j • qrColumn A j := by
    ext i
    simp [qrColumn, Matrix.mulVec, dotProduct, mul_comm]
  rw [hid]
  calc
    _ ≤ ∑ j, ‖x j • qrColumn A j‖ := norm_sum_le _ _
    _ = ∑ j, ‖x j‖ * ‖qrColumn A j‖ := by simp only [norm_smul]
    _ ≤ ∑ _j : Fin n, ‖x‖ * M := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul (PiLp.norm_apply_le x j) (hcolumn j)
        (norm_nonneg _) (norm_nonneg x)
    _ = (n : ℝ) * M * ‖x‖ := by simp; ring

@[expose] noncomputable def qrCoordinateMask {n : ℕ} (p : Fin n → Prop)
    (v : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) := by
  classical
  exact toLp 2 (fun i => if p i then v i else 0)

theorem qrCoordinateMask_sub {n : ℕ} (p : Fin n → Prop)
    (v w : EuclideanSpace ℂ (Fin n)) :
    qrCoordinateMask p (v - w) = qrCoordinateMask p v - qrCoordinateMask p w := by
  classical
  ext i
  by_cases h : p i <;> simp [qrCoordinateMask, h]

theorem qrCoordinateMask_eq_self {n : ℕ} (p : Fin n → Prop)
    (v : EuclideanSpace ℂ (Fin n)) (hv : ∀ i, ¬p i → v i = 0) :
    qrCoordinateMask p v = v := by
  classical
  ext i
  by_cases h : p i
  · simp [qrCoordinateMask, h]
  · simp [qrCoordinateMask, h, hv i h]

theorem qrCoordinateMask_norm_le {n : ℕ} (p : Fin n → Prop)
    (v : EuclideanSpace ℂ (Fin n)) : ‖qrCoordinateMask p v‖ ≤ ‖v‖ := by
  classical
  have hs : ‖qrCoordinateMask p v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    apply Finset.sum_le_sum
    intro i hi
    by_cases h : p i
    · simp [qrCoordinateMask, h]
    · simp [qrCoordinateMask, h]
  nlinarith [norm_nonneg (qrCoordinateMask p v), norm_nonneg v]

theorem qrCoordinateMask_error {n : ℕ} (p : Fin n → Prop)
    (v w : EuclideanSpace ℂ (Fin n)) (hw : ∀ i, ¬p i → w i = 0) :
    ‖qrCoordinateMask p v - w‖ ≤ ‖v - w‖ := by
  rw [← qrCoordinateMask_eq_self p w hw, ← qrCoordinateMask_sub]
  rw [qrCoordinateMask_eq_self p w hw]
  exact qrCoordinateMask_norm_le p (v - w)

end SchurFormal
