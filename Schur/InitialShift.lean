module

public import Schur.MatrixRounding
public import Schur.ConcreteNewtonStep
public import Mathlib.Tactic

/-! Initial shift/rotation arithmetic for the concrete Newton iteration. -/

public section
namespace SchurFormal

@[expose] noncomputable def shiftOrientation {m : ℕ} (horizontal : Bool)
    (C : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  if horizontal then (-Complex.I : ℂ) • C else C

@[expose] noncomputable def shiftReference {m : ℕ} (horizontal : Bool)
    (C : Matrix (Fin m) (Fin m) ℂ) (c : ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  shiftOrientation horizontal C - (c : ℂ) • 1

@[expose] noncomputable def roundedInitialShift (b : ℕ) {m : ℕ} (horizontal : Bool)
    (C : Matrix (Fin m) (Fin m) ℂ) (c : ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  roundedMatrixAdd b (roundMatrix b (shiftOrientation horizontal C)) (((-c : ℝ) : ℂ) • 1)

theorem shiftOrientation_norm {m : ℕ} (horizontal : Bool)
    (C : Matrix (Fin m) (Fin m) ℂ) :
    spectralNorm (shiftOrientation horizontal C) = spectralNorm C := by
  cases horizontal with
  | false => rfl
  | true =>
    change spectralNorm ((-Complex.I : ℂ) • C) = spectralNorm C
    rw [spectralNorm_smul]
    norm_num

theorem roundedInitialShift_error (b : ℕ) (hb : 2 ≤ b) {m : ℕ} (hm : 1 ≤ m)
    (horizontal : Bool) (C : Matrix (Fin m) (Fin m) ℂ) (c q : ℝ)
    (hC : spectralNorm C ≤ 3) (hc : |c| ≤ 5) (hq : q ≤ 1 / 4)
    (hD : (m : ℝ) ^ 2 * roundingUnit b ≤ q) :
    spectralNorm (roundedInitialShift b horizontal C c - shiftReference horizontal C c) ≤ 12 * q := by
  let : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
  let O := shiftOrientation horizontal C
  let X := roundMatrix b O
  let Z : Matrix (Fin m) (Fin m) ℂ := (((-c : ℝ) : ℂ) • 1)
  have hu := (roundingUnit_pos b).le
  have hq0 : 0 ≤ q := (by positivity : 0 ≤ (m : ℝ) ^ 2 * roundingUnit b).trans hD
  have hO : spectralNorm O ≤ 3 := by simpa only [O, shiftOrientation_norm] using hC
  have hRound : spectralNorm (X - O) ≤ 3 * q := by
    have h := roundMatrix_error b hb O
    have hw := mul_le_mul hD hO (spectralNorm_nonneg O) hq0
    exact h.trans (by nlinarith)
  have hX : spectralNorm X ≤ 4 := by
    have h := spectralNorm_add_le (X - O) O
    rw [sub_add_cancel] at h
    nlinarith
  have hZ : spectralNorm Z ≤ 5 := by
    change spectralNorm (((-c : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) ≤ 5
    rw [spectralNorm_smul, spectralNorm_one, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_neg]
    exact hc
  have hAdd : spectralNorm (roundedMatrixAdd b X Z - (X + Z)) ≤ 9 * q := by
    have h := roundedMatrixAdd_error b hb X Z
    have hw := mul_le_mul hD (add_le_add hX hZ)
      (add_nonneg (spectralNorm_nonneg X) (spectralNorm_nonneg Z)) hq0
    exact h.trans (by nlinarith)
  have hid : roundedMatrixAdd b X Z - (O + Z) =
      (roundedMatrixAdd b X Z - (X + Z)) + (X - O) := by abel
  have hRef : O + Z = shiftReference horizontal C c := by
    dsimp [Z, shiftReference, O]
    simp only [Complex.ofReal_neg, neg_smul, sub_eq_add_neg]
  change spectralNorm (roundedMatrixAdd b X Z - shiftReference horizontal C c) ≤ _
  rw [← hRef, hid]
  exact (spectralNorm_add_le _ _).trans (by linarith)

theorem roundedInitialShift_local_error (b : ℕ) (hb : 2 ≤ b) {m : ℕ} (hm : 1 ≤ m)
    (horizontal : Bool) (C : Matrix (Fin m) (Fin m) ℂ) (c q K B : ℝ)
    (hC : spectralNorm C ≤ 3) (hc : |c| ≤ 5) (hq : q ≤ 1 / 4)
    (hD : (m : ℝ) ^ 2 * roundingUnit b ≤ q) (hK : 1 ≤ K) (hB : 4 ≤ B) :
    spectralNorm (roundedInitialShift b horizontal C c - shiftReference horizontal C c) ≤
      q * (K * B) ^ 3 := by
  have h := roundedInitialShift_error b hb hm horizontal C c q hC hc hq hD
  have hu := (roundingUnit_pos b).le
  have hq0 : 0 ≤ q := (by positivity : 0 ≤ (m : ℝ) ^ 2 * roundingUnit b).trans hD
  have hKB : 4 ≤ K * B := by nlinarith [mul_nonneg (sub_nonneg.mpr hK) (show 0 ≤ B by linarith)]
  have hcube : 64 ≤ (K * B) ^ 3 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 4) hKB 3
    norm_num at hp
    exact hp
  have hw := mul_le_mul_of_nonneg_left hcube hq0
  nlinarith

end SchurFormal
