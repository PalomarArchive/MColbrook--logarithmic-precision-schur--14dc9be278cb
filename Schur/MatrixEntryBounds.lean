module

public import Schur.SpectralNorm
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! Entrywise bounds for the exact Euclidean operator norm in the model. -/

public section

namespace SchurFormal

open WithLp
open scoped Matrix Matrix.Norms.L2Operator

set_option backward.isDefEq.respectTransparency false

theorem norm_apply_le_euclideanNorm {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    ‖x i‖ ≤ euclideanNorm x := by
  rw [euclideanNorm_eq_norm_toLp]
  have hs : ‖(toLp 2 x : EuclideanSpace ℂ (Fin n))‖ ^ 2 = ∑ j, ‖x j‖ ^ 2 := by
    simpa using EuclideanSpace.norm_sq_eq (toLp 2 x : EuclideanSpace ℂ (Fin n))
  have hi : ‖x i‖ ^ 2 ≤ ∑ j, ‖x j‖ ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg ‖x j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg (x i), norm_nonneg (toLp 2 x : EuclideanSpace ℂ (Fin n))]

theorem euclideanNorm_le_sum_norm {n : ℕ} (x : Fin n → ℂ) :
    euclideanNorm x ≤ ∑ i, ‖x i‖ := by
  rw [euclideanNorm_eq_norm_toLp]
  have hdecomp : (toLp 2 x : EuclideanSpace ℂ (Fin n)) =
      ∑ i, PiLp.single 2 i (x i) := by
    ext i
    simp
  rw [hdecomp]
  calc
    _ ≤ ∑ i, ‖(PiLp.single 2 i (x i) : EuclideanSpace ℂ (Fin n))‖ := norm_sum_le _ _
    _ = _ := by simp

theorem norm_entry_le_spectralNorm {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    ‖A i j‖ ≤ spectralNorm A := by
  let e : Fin n → ℂ := Pi.single j 1
  have he : euclideanNorm e = 1 := by
    rw [euclideanNorm_eq_norm_toLp]
    change ‖(PiLp.single 2 j (1 : ℂ) : EuclideanSpace ℂ (Fin n))‖ = 1
    simp
  have hm := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A).le_opNorm (toLp 2 e)
  have hi := norm_apply_le_euclideanNorm (A *ᵥ e) i
  have hA : euclideanNorm (A *ᵥ e) ≤ spectralNorm A := by
    simpa only [Matrix.toEuclideanCLM_toLp, ← euclideanNorm_eq_norm_toLp,
      ← spectralNorm_eq_opNorm, he, mul_one] using hm
  have hentry : (A *ᵥ e) i = A i j := by simp [e]
  rw [hentry] at hi
  exact hi.trans hA

/-- A deliberately crude bound, valid also for order zero. -/
theorem spectralNorm_le_card_sq_mul {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hentry : ∀ i j, ‖A i j‖ ≤ M) :
    spectralNorm A ≤ (n : ℝ) ^ 2 * M := by
  rw [spectralNorm_eq_opNorm]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [← euclideanNorm_ofLp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A x),
    Matrix.ofLp_toEuclideanCLM]
  calc
    euclideanNorm (A *ᵥ ofLp x) ≤ ∑ i, ‖(A *ᵥ ofLp x) i‖ :=
      euclideanNorm_le_sum_norm _
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, M * ‖x‖ := by
      apply Finset.sum_le_sum
      intro i hi
      change ‖∑ j, A i j * (ofLp x) j‖ ≤ _
      calc
        _ ≤ ∑ j, ‖A i j * (ofLp x) j‖ := norm_sum_le _ _
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro j hj
          rw [norm_mul]
          have hx : ‖(ofLp x) j‖ ≤ ‖x‖ := by
            simpa only [euclideanNorm_ofLp] using norm_apply_le_euclideanNorm (ofLp x) j
          exact mul_le_mul (hentry i j) hx (norm_nonneg _) hM
    _ = (n : ℝ) ^ 2 * M * ‖x‖ := by simp; ring

end SchurFormal
