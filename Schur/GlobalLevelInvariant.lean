module

public import Schur.BasisAccumulation
public import Schur.LocalErrors

/-! Additive full-matrix error under unitary changes of basis. The step
estimate may depend on the already established global error and norm caps. -/

public section

open scoped Matrix.Norms.L2Operator

namespace SchurFormal.GlobalLevelInvariant

set_option backward.isDefEq.respectTransparency false

open BasisAccumulation

theorem unitary_matrix_left_inverse {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : U.conjTranspose * U = 1 := hU.1

theorem unitary_matrix_right_inverse {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ)
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) : U * U.conjTranspose = 1 := hU.2

theorem unitary_conjugation_norm_le {n : ℕ} (hn : 1 ≤ n)
    (U X : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    spectralNorm (U * X * U.conjTranspose) ≤ spectralNorm X := by
  have hU1 := unitary_spectralNorm_eq_one hn U hU
  calc
    _ ≤ spectralNorm (U * X) * spectralNorm U.conjTranspose := spectralNorm_mul_le _ _
    _ ≤ (spectralNorm U * spectralNorm X) * spectralNorm U.conjTranspose :=
      mul_le_mul_of_nonneg_right (spectralNorm_mul_le _ _) (spectralNorm_nonneg _)
    _ = _ := by rw [spectralNorm_conjTranspose, hU1]; ring

@[expose] noncomputable def transportedLevelError {n : ℕ}
    (Z S : ℕ → Matrix (Fin n) (Fin n) ℂ) (j : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  exactBasisProduct Z j * S j * (exactBasisProduct Z j).conjTranspose - S 0

theorem transportedLevelError_zero {n : ℕ}
    (Z S : ℕ → Matrix (Fin n) (Fin n) ℂ) : transportedLevelError Z S 0 = 0 := by
  simp [transportedLevelError, exactBasisProduct]

theorem transportedLevelError_similarity {n : ℕ}
    (Z S : ℕ → Matrix (Fin n) (Fin n) ℂ) (j : ℕ)
    (hW : exactBasisProduct Z j ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    S j = (exactBasisProduct Z j).conjTranspose *
      (S 0 + transportedLevelError Z S j) * exactBasisProduct Z j := by
  have hi := unitary_matrix_left_inverse (exactBasisProduct Z j) hW
  dsimp [transportedLevelError]
  have hs : S 0 + (exactBasisProduct Z j * S j * (exactBasisProduct Z j).conjTranspose - S 0) =
      exactBasisProduct Z j * S j * (exactBasisProduct Z j).conjTranspose := by abel
  rw [hs]
  calc
    _ = (exactBasisProduct Z j).conjTranspose * exactBasisProduct Z j * S j *
        ((exactBasisProduct Z j).conjTranspose * exactBasisProduct Z j) := by rw [hi]; simp
    _ = _ := by noncomm_ring

theorem transportedLevelError_increment {n : ℕ}
    (Z S : ℕ → Matrix (Fin n) (Fin n) ℂ) (j : ℕ)
    (hZ : Z j ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    transportedLevelError Z S (j + 1) - transportedLevelError Z S j =
      exactBasisProduct Z (j + 1) *
        (S (j + 1) - (Z j).conjTranspose * S j * Z j) *
          (exactBasisProduct Z (j + 1)).conjTranspose := by
  have hi := unitary_matrix_right_inverse (Z j) hZ
  have hw : exactBasisProduct Z (j + 1) = exactBasisProduct Z j * Z j := rfl
  have hc : exactBasisProduct Z (j + 1) * ((Z j).conjTranspose * S j * Z j) *
      (exactBasisProduct Z (j + 1)).conjTranspose =
      exactBasisProduct Z j * S j * (exactBasisProduct Z j).conjTranspose := by
    rw [hw, Matrix.conjTranspose_mul]
    calc
      _ = exactBasisProduct Z j * (Z j * (Z j).conjTranspose) * S j *
          (Z j * (Z j).conjTranspose) * (exactBasisProduct Z j).conjTranspose := by noncomm_ring
      _ = _ := by rw [hi]; simp
  dsimp [transportedLevelError]
  rw [mul_sub, sub_mul, hc]
  abel

theorem transportedLevelError_bound {n : ℕ} (hn : 1 ≤ n)
    (Z S : ℕ → Matrix (Fin n) (Fin n) ℂ) (D : ℕ) (d : ℝ)
    (hZ : ∀ k, k < D → Z k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hstep : ∀ k, k < D → spectralNorm (S (k + 1) - (Z k).conjTranspose * S k * Z k) ≤ d)
    (j : ℕ) (hj : j ≤ D) :
    spectralNorm (transportedLevelError Z S j) ≤ (j : ℝ) * d := by
  have ht := dist_le_sum_adjacent (transportedLevelError Z S) j
  have hterms : ∀ k ∈ Finset.range j,
      dist (transportedLevelError Z S (k + 1)) (transportedLevelError Z S k) ≤ d := by
    intro k hk
    have hkD : k < D := by have := Finset.mem_range.mp hk; omega
    rw [dist_eq_norm, ← spectralNorm_eq_l2_opNorm, transportedLevelError_increment Z S k (hZ k hkD)]
    exact (unitary_conjugation_norm_le hn (exactBasisProduct Z (k + 1)) _
      (exactBasisProduct_unitary Z D hZ (k + 1) (by omega))).trans (hstep k hkD)
  have hs : (∑ k ∈ Finset.range j,
      dist (transportedLevelError Z S (k + 1)) (transportedLevelError Z S k)) ≤ (j : ℝ) * d := by
    calc
      _ ≤ ∑ _k ∈ Finset.range j, d := Finset.sum_le_sum hterms
      _ = _ := by simp
  have hb := ht.trans hs
  simpa only [transportedLevelError_zero, dist_zero_right, ← spectralNorm_eq_l2_opNorm] using hb

/-- The norm cap needed by the rounded level estimate follows inductively.
No level estimate is assumed outside its justified domain. -/
theorem globalLevel_error_induction {n : ℕ} (hn : 1 ≤ n)
    (Z S : ℕ → Matrix (Fin n) (Fin n) ℂ) (D : ℕ) (d : ℝ) (hd : 0 ≤ d)
    (hS0 : spectralNorm (S 0) ≤ 3 / 2) (hDd : (D : ℝ) * d ≤ 1 / 4)
    (hZ : ∀ k, k < D → Z k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hstep : ∀ k, k < D →
      spectralNorm (transportedLevelError Z S k) ≤ (k : ℝ) * d → spectralNorm (S k) ≤ 2 →
      spectralNorm (S (k + 1) - (Z k).conjTranspose * S k * Z k) ≤ d) :
    ∀ j, j ≤ D →
      S j = (exactBasisProduct Z j).conjTranspose *
        (S 0 + transportedLevelError Z S j) * exactBasisProduct Z j ∧
      spectralNorm (transportedLevelError Z S j) ≤ (j : ℝ) * d ∧
      spectralNorm (S j) ≤ spectralNorm (S 0) + (j : ℝ) * d ∧ spectralNorm (S j) < 2 := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have hp : ∀ k, k < j →
        spectralNorm (S (k + 1) - (Z k).conjTranspose * S k * Z k) ≤ d := by
      intro k hk
      have hkD : k < D := by omega
      have hb := ih k hk (by omega : k ≤ D)
      exact hstep k hkD hb.2.1 hb.2.2.2.le
    have hF := transportedLevelError_bound hn Z S j d (fun k hk => hZ k (by omega)) hp j le_rfl
    have hW := exactBasisProduct_unitary Z D hZ j hj
    have hW1 := unitary_spectralNorm_eq_one hn (exactBasisProduct Z j) hW
    have hId := transportedLevelError_similarity Z S j hW
    have hSnorm : spectralNorm (S j) ≤ spectralNorm (S 0) + (j : ℝ) * d := by
      calc
        _ = spectralNorm ((exactBasisProduct Z j).conjTranspose *
            (S 0 + transportedLevelError Z S j) * exactBasisProduct Z j) := congrArg spectralNorm hId
        _ ≤ (spectralNorm (exactBasisProduct Z j).conjTranspose *
              spectralNorm (S 0 + transportedLevelError Z S j)) * spectralNorm (exactBasisProduct Z j) :=
          (spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            (spectralNorm_mul_le _ _) (spectralNorm_nonneg _))
        _ = spectralNorm (S 0 + transportedLevelError Z S j) := by rw [spectralNorm_conjTranspose, hW1]; ring
        _ ≤ spectralNorm (S 0) + spectralNorm (transportedLevelError Z S j) := spectralNorm_add_le _ _
        _ ≤ _ := add_le_add (le_refl _) hF
    have hjR : (j : ℝ) ≤ (D : ℝ) := by exact_mod_cast hj
    have hjd := mul_le_mul_of_nonneg_right hjR hd
    exact ⟨hId, hF, hSnorm, by linarith⟩

end SchurFormal.GlobalLevelInvariant
