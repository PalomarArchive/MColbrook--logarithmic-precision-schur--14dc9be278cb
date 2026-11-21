module

public import Schur.QRMaskedStep
public import Schur.QRAccumulation
public import Mathlib.Tactic

/-! A finite full Householder QR kernel. The stored left transform is
accumulated by the same rounded left application as R. Its adjoint is the
returned basis. All columns, including zero columns, are permitted. -/

public section

namespace SchurFormal

@[expose] noncomputable def qrHouseholderStates (b : ℕ) {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) ℂ) : ℕ →
      Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ
  | 0 => (Y, 1)
  | k + 1 =>
    let previous := qrHouseholderStates b Y k
    if hk : k < n then
      let j : Fin n := ⟨k, hk⟩
      let x := qrTailPart j (qrColumn previous.1 j)
      (qrRoundedRStep b j previous.1,
        qrRoundedHouseholderMatrixApply b j x previous.2)
    else previous

@[expose] noncomputable def qrHouseholderReflectors (b : ℕ) {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  if hk : k < n then qrCurrentReflector ⟨k, hk⟩ (qrHouseholderStates b Y k).1 else 1

@[expose] noncomputable def qrHouseholderProducts (b : ℕ) {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) ℂ) : ℕ → Matrix (Fin n) (Fin n) ℂ
  | 0 => 1
  | k + 1 => qrHouseholderReflectors b Y k * qrHouseholderProducts b Y k

@[expose] noncomputable def qrHouseholderQ (b : ℕ) {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (qrHouseholderStates b Y n).2.conjTranspose

@[expose] noncomputable def qrHouseholderR (b : ℕ) {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (qrHouseholderStates b Y n).1

theorem qrHouseholderStates_triangularThrough (b : ℕ) {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) ℂ) :
    ∀ k, qrTriangularThrough (qrHouseholderStates b Y k).1 k := by
  intro k
  induction k with
  | zero => exact qrTriangularThrough_zero Y
  | succ k ih =>
    by_cases hk : k < n
    · simpa only [qrHouseholderStates, dite_eq_left hk] using
        qrRoundedRStep_triangularThrough b ⟨k, hk⟩ (qrHouseholderStates b Y k).1
    · simp only [qrHouseholderStates, dite_eq_right hk]
      intro i j hj hij
      exact ih i j (by have h := j.isLt; omega) hij

theorem qrHouseholderReflectors_unitary (b : ℕ) {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    qrHouseholderReflectors b Y k ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  by_cases hk : k < n
  · simp only [qrHouseholderReflectors, dite_eq_left hk]
    exact qrCurrentReflector_unitary _ _
  · simp only [qrHouseholderReflectors, dite_eq_right hk]
    exact (Matrix.unitaryGroup (Fin n) ℂ).one_mem

theorem qrHouseholderProducts_unitary (b : ℕ) {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) :
    qrHouseholderProducts b Y k ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  exact qrAccumulation_unitary (qrHouseholderReflectors b Y) (qrHouseholderProducts b Y)
    rfl (qrHouseholderReflectors_unitary b Y) (fun _ => rfl) k

theorem qrHouseholderR_step_error (b : ℕ) (hb : 2 ≤ b) {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) ℂ)
    (hsmall : (n : ℝ) * roundingUnit b ≤ 1 / 1024) (k : ℕ) :
    spectralNorm ((qrHouseholderStates b Y (k + 1)).1 -
      qrHouseholderReflectors b Y k * (qrHouseholderStates b Y k).1) ≤
      4096 * (n : ℝ) ^ 2 * roundingUnit b * spectralNorm (qrHouseholderStates b Y k).1 := by
  have hu := (roundingUnit_pos b).le
  by_cases hk : k < n
  · simpa only [qrHouseholderStates, qrHouseholderReflectors, dite_eq_left hk] using
      qrRoundedRStep_error b hb ⟨k, hk⟩ (qrHouseholderStates b Y k).1
        (qrHouseholderStates_triangularThrough b Y k) hsmall
  · simp only [qrHouseholderStates, qrHouseholderReflectors, dite_eq_right hk,
      Matrix.one_mul, sub_self, spectralNorm_zero]
    exact mul_nonneg (by positivity) (spectralNorm_nonneg _)

theorem qrHouseholderU_step_error (b : ℕ) (hb : 2 ≤ b) {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) ℂ)
    (hsmall : (n : ℝ) * roundingUnit b ≤ 1 / 1024) (k : ℕ) :
    spectralNorm ((qrHouseholderStates b Y (k + 1)).2 -
      qrHouseholderReflectors b Y k * (qrHouseholderStates b Y k).2) ≤
      4096 * (n : ℝ) ^ 2 * roundingUnit b * spectralNorm (qrHouseholderStates b Y k).2 := by
  have hu := (roundingUnit_pos b).le
  by_cases hk : k < n
  · simpa only [qrHouseholderStates, qrHouseholderReflectors, dite_eq_left hk, qrCurrentReflector] using
      qrRoundedHouseholderMatrixApply_error b hb ⟨k, hk⟩
        (qrTailPart ⟨k, hk⟩ (qrColumn (qrHouseholderStates b Y k).1 ⟨k, hk⟩))
        (qrHouseholderStates b Y k).2 hsmall
  · simp only [qrHouseholderStates, qrHouseholderReflectors, dite_eq_right hk,
      Matrix.one_mul, sub_self, spectralNorm_zero]
    exact mul_nonneg (by positivity) (spectralNorm_nonneg _)

theorem qrHouseholderR_error (b : ℕ) (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (Y : Matrix (Fin n) (Fin n) ℂ)
    (hkernel : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b ≤ 1 / 4) :
    spectralNorm (qrHouseholderR b Y - qrHouseholderProducts b Y n * Y) ≤
      8192 * (n : ℝ) ^ 3 * roundingUnit b * spectralNorm Y := by
  exact qrAccumulation_kernel_error4096 b n hn Y (qrHouseholderReflectors b Y)
    (fun k => (qrHouseholderStates b Y k).1) (qrHouseholderProducts b Y) rfl rfl
    (qrHouseholderReflectors_unitary b Y) (fun _ => rfl)
    (qrHouseholderR_step_error b hb Y (qrKernel_roundingUnit_small b n hn hkernel)) hkernel

theorem qrHouseholderU_error (b : ℕ) (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (Y : Matrix (Fin n) (Fin n) ℂ)
    (hkernel : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b ≤ 1 / 4) :
    spectralNorm ((qrHouseholderStates b Y n).2 - qrHouseholderProducts b Y n) ≤
      8192 * (n : ℝ) ^ 3 * roundingUnit b := by
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have he := qrAccumulation_kernel_error4096 b n hn (1 : Matrix (Fin n) (Fin n) ℂ)
    (qrHouseholderReflectors b Y) (fun k => (qrHouseholderStates b Y k).2)
    (qrHouseholderProducts b Y) rfl rfl (qrHouseholderReflectors_unitary b Y) (fun _ => rfl)
    (qrHouseholderU_step_error b hb Y (qrKernel_roundingUnit_small b n hn hkernel)) hkernel
  simpa only [Matrix.mul_one, spectralNorm_one, mul_one] using he

theorem qrHouseholderR_upperTriangular (b : ℕ) {n : ℕ}
    (Y : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) (hij : j.val < i.val) :
    qrHouseholderR b Y i j = 0 :=
  qrHouseholderStates_triangularThrough b Y n i j j.isLt hij

end SchurFormal
