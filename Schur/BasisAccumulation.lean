module

public import Schur.MatrixMultiplication
public import Mathlib.Tactic.NoncommRing

/-! Accumulation of the actual rounded basis products. The exact comparison
is the product of unitary QR comparisons from the completed levels. -/

public section

open scoped Matrix.Norms.L2Operator

namespace SchurFormal.BasisAccumulation

theorem one_add_pow_le_reciprocal (q : ℝ) (hq : 0 ≤ q) (m : ℕ) :
    (m : ℝ) * q < 1 → (1 + q) ^ m ≤ 1 / (1 - (m : ℝ) * q) := by
  induction m with
  | zero => intro _; norm_num
  | succ m ih =>
    intro hm
    have hm' : ((m : ℝ) + 1) * q < 1 := by simpa only [Nat.cast_succ] using hm
    have hbefore : (m : ℝ) * q < 1 := by nlinarith
    have hd0 : 0 < 1 - (m : ℝ) * q := by linarith
    have hd1 : 0 < 1 - ((m : ℝ) + 1) * q := by linarith
    calc
      _ = (1 + q) ^ m * (1 + q) := pow_succ _ _
      _ ≤ (1 / (1 - (m : ℝ) * q)) * (1 + q) :=
        mul_le_mul_of_nonneg_right (ih hbefore) (by linarith)
      _ = (1 + q) / (1 - (m : ℝ) * q) := by ring
      _ ≤ 1 / (1 - ((m : ℝ) + 1) * q) := by
        apply (div_le_div_iff₀ hd0 hd1).mpr
        have hp : 0 ≤ ((m : ℝ) + 1) * q ^ 2 := by positivity
        nlinarith
      _ = _ := by rw [Nat.cast_succ]

theorem one_add_pow_linear_bound (q : ℝ) (hq : 0 ≤ q) (m : ℕ)
    (hm : (m : ℝ) * q ≤ 1 / 2) : (1 + q) ^ m ≤ 1 + 2 * (m : ℝ) * q := by
  have ht : 0 ≤ (m : ℝ) * q := by positivity
  have hd : 0 < 1 - (m : ℝ) * q := by linarith
  refine (one_add_pow_le_reciprocal q hq m (by linarith)).trans ?_
  apply (div_le_iff₀ hd).mpr
  have hp : 0 ≤ ((m : ℝ) * q) * (1 - 2 * ((m : ℝ) * q)) :=
    mul_nonneg ht (by linarith)
  nlinarith

theorem unitary_spectralNorm_eq_one {n : ℕ} (hn : 1 ≤ n)
    (U : Matrix (Fin n) (Fin n) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    spectralNorm U = 1 := by
  letI : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have ht := spectralNorm_unitary_mul U (1 : Matrix (Fin n) (Fin n) ℂ) hU
  simpa only [mul_one, spectralNorm_one] using ht

theorem roundedBasis_one_step {n : ℕ} (hn : 1 ≤ n) (b : ℕ) (hb : 2 ≤ b)
    (Q W H Z : Matrix (Fin n) (Fin n) ℂ) (q : ℝ) (hq : 0 ≤ q) (hqsmall : q ≤ 1 / 4)
    (hprecision : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b ≤ q)
    (hW : W ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hZ : Z ∈ Matrix.unitaryGroup (Fin n) ℂ) (hH : spectralNorm (H - Z) ≤ q) :
    1 + spectralNorm (roundedMatrixMul b Q H - W * Z) ≤
      (1 + q) ^ 2 * (1 + spectralNorm (Q - W)) := by
  let e := spectralNorm (Q - W)
  have he : 0 ≤ e := spectralNorm_nonneg _
  have hW1 := unitary_spectralNorm_eq_one hn W hW
  have hZ1 := unitary_spectralNorm_eq_one hn Z hZ
  have hQnorm : spectralNorm Q ≤ 1 + e := by
    have hid : Q = (Q - W) + W := by abel
    calc
      _ ≤ spectralNorm (Q - W) + spectralNorm W := by
        conv_lhs => rw [hid]
        exact spectralNorm_add_le _ _
      _ = _ := by rw [hW1]; dsimp [e]; ring
  have hHnorm : spectralNorm H ≤ 1 + q := by
    have hid : H = (H - Z) + Z := by abel
    have ht : spectralNorm H ≤ spectralNorm (H - Z) + spectralNorm Z := by
      conv_lhs => rw [hid]
      exact spectralNorm_add_le _ _
    linarith
  have hround := matrixMultiplicationKernelBound hn b hb Q H (hprecision.trans hqsmall)
  have hroundq : spectralNorm (roundedMatrixMul b Q H - Q * H) ≤
      q * spectralNorm Q * spectralNorm H := hround.trans
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hprecision (spectralNorm_nonneg Q)) (spectralNorm_nonneg H))
  have hroundcoarse : spectralNorm (roundedMatrixMul b Q H - Q * H) ≤
      q * (1 + e) * (1 + q) := by
    calc
      _ ≤ q * spectralNorm Q * spectralNorm H := hroundq
      _ ≤ q * (1 + e) * spectralNorm H :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hQnorm hq) (spectralNorm_nonneg H)
      _ ≤ _ := mul_le_mul_of_nonneg_left hHnorm (by positivity)
  have hprod : spectralNorm (Q * H - W * Z) ≤ e + (1 + e) * q := by
    have hid : Q * H - W * Z = (Q - W) * Z + Q * (H - Z) := by noncomm_ring
    rw [hid]
    calc
      _ ≤ spectralNorm ((Q - W) * Z) + spectralNorm (Q * (H - Z)) := spectralNorm_add_le _ _
      _ = e + spectralNorm (Q * (H - Z)) := by rw [spectralNorm_mul_unitary _ Z hZ]
      _ ≤ e + spectralNorm Q * spectralNorm (H - Z) :=
        add_le_add (le_refl e) (spectralNorm_mul_le _ _)
      _ ≤ e + spectralNorm Q * q :=
        add_le_add (le_refl e) (mul_le_mul_of_nonneg_left hH (spectralNorm_nonneg Q))
      _ ≤ _ := add_le_add (le_refl e) (mul_le_mul_of_nonneg_right hQnorm hq)
  have htri : spectralNorm (roundedMatrixMul b Q H - W * Z) ≤
      spectralNorm (roundedMatrixMul b Q H - Q * H) + spectralNorm (Q * H - W * Z) := by
    have hid : roundedMatrixMul b Q H - W * Z =
        (roundedMatrixMul b Q H - Q * H) + (Q * H - W * Z) := by abel
    rw [hid]
    exact spectralNorm_add_le _ _
  have hbnd := htri.trans (add_le_add hroundcoarse hprod)
  dsimp [e] at *
  nlinarith

@[expose] noncomputable def exactBasisProduct {n : ℕ}
    (Z : ℕ → Matrix (Fin n) (Fin n) ℂ) : ℕ → Matrix (Fin n) (Fin n) ℂ
  | 0 => 1
  | j + 1 => exactBasisProduct Z j * Z j

@[expose] noncomputable def roundedBasisProduct {n : ℕ} (b : ℕ)
    (H : ℕ → Matrix (Fin n) (Fin n) ℂ) : ℕ → Matrix (Fin n) (Fin n) ℂ
  | 0 => 1
  | j + 1 => roundedMatrixMul b (roundedBasisProduct b H j) (H j)

theorem exactBasisProduct_unitary {n : ℕ} (Z : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (D : ℕ) (hZ : ∀ k, k < D → Z k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∀ j, j ≤ D → exactBasisProduct Z j ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  intro j
  induction j with
  | zero => intro _; exact (Matrix.unitaryGroup (Fin n) ℂ).one_mem
  | succ j ih =>
    intro hj
    change exactBasisProduct Z j * Z j ∈ Matrix.unitaryGroup (Fin n) ℂ
    exact (Matrix.unitaryGroup (Fin n) ℂ).mul_mem (ih (by omega)) (hZ j (by omega))

theorem roundedBasisProduct_growth {n : ℕ} (hn : 1 ≤ n) (b : ℕ) (hb : 2 ≤ b)
    (H Z : ℕ → Matrix (Fin n) (Fin n) ℂ) (D : ℕ) (q : ℝ)
    (hq : 0 ≤ q) (hqsmall : q ≤ 1 / 4)
    (hprecision : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b ≤ q)
    (hZ : ∀ k, k < D → Z k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hH : ∀ k, k < D → spectralNorm (H k - Z k) ≤ q) :
    ∀ j, j ≤ D →
      1 + spectralNorm (roundedBasisProduct b H j - exactBasisProduct Z j) ≤ (1 + q) ^ (2 * j) := by
  intro j
  induction j with
  | zero => intro _; simp [roundedBasisProduct, exactBasisProduct, spectralNorm_zero]
  | succ j ih =>
    intro hj
    have hWj := exactBasisProduct_unitary Z D hZ j (by omega)
    have hstep := roundedBasis_one_step hn b hb (roundedBasisProduct b H j)
      (exactBasisProduct Z j) (H j) (Z j) q hq hqsmall hprecision hWj
      (hZ j (by omega)) (hH j (by omega))
    change 1 + spectralNorm (roundedMatrixMul b (roundedBasisProduct b H j) (H j) -
      exactBasisProduct Z j * Z j) ≤ _
    calc
      _ ≤ (1 + q) ^ 2 * (1 + spectralNorm
          (roundedBasisProduct b H j - exactBasisProduct Z j)) := hstep
      _ ≤ (1 + q) ^ 2 * (1 + q) ^ (2 * j) :=
        mul_le_mul_of_nonneg_left (ih (by omega)) (sq_nonneg (1 + q))
      _ = _ := by
        rw [← pow_add]
        congr 1
        omega

/-- The estimate holds at every completed level, including early termination. -/
theorem roundedBasisProduct_error_bound {n : ℕ} (hn : 1 ≤ n) (b : ℕ) (hb : 2 ≤ b)
    (H Z : ℕ → Matrix (Fin n) (Fin n) ℂ) (D : ℕ) (q δ : ℝ)
    (hq : 0 ≤ q) (hqsmall : q ≤ 1 / 4) (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hprecision : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b ≤ q)
    (hDq : (D : ℝ) * q ≤ δ / 1024)
    (hZ : ∀ k, k < D → Z k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hH : ∀ k, k < D → spectralNorm (H k - Z k) ≤ q) :
    ∀ j, j ≤ D →
      spectralNorm (roundedBasisProduct b H j - exactBasisProduct Z j) ≤ 4 * (D : ℝ) * q ∧
      spectralNorm (roundedBasisProduct b H j - exactBasisProduct Z j) ≤ δ / 256 := by
  intro j hj
  have hg := roundedBasisProduct_growth hn b hb H Z D q hq hqsmall hprecision hZ hH j hj
  have hjR : (j : ℝ) ≤ (D : ℝ) := by exact_mod_cast hj
  have hjq := mul_le_mul_of_nonneg_right hjR hq
  have hm : ((2 * j : ℕ) : ℝ) * q ≤ 1 / 2 := by
    simp only [Nat.cast_mul, Nat.cast_ofNat]
    nlinarith
  have hp := one_add_pow_linear_bound q hq (2 * j) hm
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hp
  have he : spectralNorm (roundedBasisProduct b H j - exactBasisProduct Z j) ≤ 4 * (D : ℝ) * q := by
    nlinarith
  exact ⟨he, he.trans (by nlinarith)⟩

end SchurFormal.BasisAccumulation
