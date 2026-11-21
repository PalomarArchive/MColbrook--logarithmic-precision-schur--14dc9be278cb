module
public import Schur.LevelUpdate
public section
namespace SchurFormal.LevelUpdate

@[expose] noncomputable def roundedTripleProductLeft {n : ℕ} (b : ℕ)
    (A B C : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  roundedMatrixMul b (roundedMatrixMul b A B) C

theorem roundedTripleProductLeft_error {n : ℕ} (hn : 1≤n) (b : ℕ) (hb : 2≤b)
    (q : ℝ) (hq : 0≤q) (hqsmall : q≤1/4)
    (hprecision : (2 : ℝ)^20*(n : ℝ)^6*roundingUnit b≤q)
    (A B C : Matrix (Fin n) (Fin n) ℂ) :
    spectralNorm (roundedTripleProductLeft b A B C-A*B*C)≤
      q*(2+q)*spectralNorm A*spectralNorm B*spectralNorm C := by
  let R := roundedMatrixMul b A B
  have hA := spectralNorm_nonneg A
  have hB := spectralNorm_nonneg B
  have hC := spectralNorm_nonneg C
  have hinner := roundedMatrixMul_common_error hn b hb q hqsmall hprecision A B
  have houter := roundedMatrixMul_common_error hn b hb q hqsmall hprecision R C
  have hR : spectralNorm R≤(1+q)*spectralNorm A*spectralNorm B := by
    have hid : R=(R-A*B)+A*B := by abel
    have ht : spectralNorm R≤spectralNorm (R-A*B)+spectralNorm (A*B) := by
      conv_lhs => rw [hid]
      exact spectralNorm_add_le _ _
    have hp := spectralNorm_mul_le A B
    nlinarith
  have hid : roundedTripleProductLeft b A B C-A*B*C =
      (roundedMatrixMul b R C-R*C)+(R-A*B)*C := by
    dsimp [roundedTripleProductLeft,R]
    noncomm_ring
  rw [hid]
  calc
    _ ≤ spectralNorm (roundedMatrixMul b R C-R*C)+spectralNorm ((R-A*B)*C) :=
      spectralNorm_add_le _ _
    _ ≤ q*spectralNorm R*spectralNorm C+spectralNorm (R-A*B)*spectralNorm C :=
      add_le_add houter (spectralNorm_mul_le _ _)
    _ ≤ q*((1+q)*spectralNorm A*spectralNorm B)*spectralNorm C+
        (q*spectralNorm A*spectralNorm B)*spectralNorm C := by gcongr
    _ = _ := by ring

@[expose] noncomputable def roundedSimilarityLeft {n : ℕ} (b : ℕ)
    (H S : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  roundedTripleProductLeft b H.conjTranspose S H
theorem roundedSimilarityLeft_error {n : ℕ} (hn : 1 ≤ n) (b : ℕ) (hb : 2 ≤ b)
    (q : ℝ) (hq : 0 ≤ q) (hqsmall : q ≤ 1 / 4)
    (hprecision : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b ≤ q)
    (H Z S : Matrix (Fin n) (Fin n) ℂ)
    (hZ : Z ∈ Matrix.unitaryGroup (Fin n) ℂ) (hH : spectralNorm (H - Z) ≤ q)
    (hS : spectralNorm S ≤ 2) :
    spectralNorm (roundedSimilarityLeft b H S - Z.conjTranspose * S * Z) ≤ 12 * q := by
  have hZ1 := BasisAccumulation.unitary_spectralNorm_eq_one hn Z hZ
  have hZn : spectralNorm Z.conjTranspose = 1 := by rw [spectralNorm_conjTranspose, hZ1]
  have hZnLe := hZn.le
  have hHZ0 := spectralNorm_nonneg (H - Z)
  have hH0 := spectralNorm_nonneg H
  have hS0 := spectralNorm_nonneg S
  have hHcap : spectralNorm H ≤ 5 / 4 := by
    have hid : H = (H - Z) + Z := by abel
    have ht : spectralNorm H ≤ spectralNorm (H - Z) + spectralNorm Z := by
      conv_lhs => rw [hid]
      exact spectralNorm_add_le _ _
    linarith
  have hq2 : 2 + q ≤ 9 / 4 := by linarith
  have hround := roundedTripleProductLeft_error hn b hb q hq hqsmall hprecision H.conjTranspose S H
  rw [spectralNorm_conjTranspose] at hround
  have hround' : spectralNorm (roundedSimilarityLeft b H S - H.conjTranspose * S * H) ≤
      (225 / 32 : ℝ) * q := by
    refine hround.trans ?_
    calc
      _ ≤ q * (9 / 4) * (5 / 4) * 2 * (5 / 4) := by gcongr
      _ = _ := by ring
  have hHad : spectralNorm (H.conjTranspose - Z.conjTranspose) ≤ q := by
    rw [← Matrix.conjTranspose_sub, spectralNorm_conjTranspose]
    exact hH
  have hid : H.conjTranspose * S * H - Z.conjTranspose * S * Z =
      (H.conjTranspose - Z.conjTranspose) * S * H + Z.conjTranspose * S * (H - Z) := by
    noncomm_ring
  have hpert : spectralNorm (H.conjTranspose * S * H - Z.conjTranspose * S * Z) ≤
      (9 / 2 : ℝ) * q := by
    rw [hid]
    calc
      _ ≤ spectralNorm ((H.conjTranspose - Z.conjTranspose) * S * H) +
          spectralNorm (Z.conjTranspose * S * (H - Z)) := spectralNorm_add_le _ _
      _ ≤ spectralNorm (H.conjTranspose - Z.conjTranspose) * spectralNorm S * spectralNorm H +
          spectralNorm Z.conjTranspose * spectralNorm S * spectralNorm (H - Z) := by
        exact add_le_add
          ((spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            (spectralNorm_mul_le _ _) (spectralNorm_nonneg H)))
          ((spectralNorm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
            (spectralNorm_mul_le _ _) (spectralNorm_nonneg (H - Z))))
      _ ≤ q * 2 * (5 / 4) + 1 * 2 * q := by gcongr
      _ = _ := by ring
  have htri : spectralNorm (roundedSimilarityLeft b H S - Z.conjTranspose * S * Z) ≤
      spectralNorm (roundedSimilarityLeft b H S - H.conjTranspose * S * H) +
      spectralNorm (H.conjTranspose * S * H - Z.conjTranspose * S * Z) := by
    have he : roundedSimilarityLeft b H S - Z.conjTranspose * S * Z =
        (roundedSimilarityLeft b H S - H.conjTranspose * S * H) +
        (H.conjTranspose * S * H - Z.conjTranspose * S * Z) := by abel
    rw [he]
    exact spectralNorm_add_le _ _
  nlinarith

@[expose] noncomputable def roundedMaskedLevelUpdateLeft {n : ℕ} (b : ℕ)
    (H : Matrix (Fin n) (Fin n) ℂ) (keep : Fin n → Fin n → Bool)
    (S : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  entryMask keep (roundedSimilarityLeft b H S)

theorem roundedMaskedLevelUpdateLeft_error {n : ℕ} (hn : 1 ≤ n) (b : ℕ) (hb : 2 ≤ b)
    (q d σ : ℝ) (hq : 0 ≤ q) (hqsmall : q ≤ 1 / 4) (hd : 0 < d)
    (hprecision : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b ≤ q)
    (hσ : Real.sqrt (n : ℝ) ≤ σ) (hbudget : q ≤ d / (128 * σ))
    (H Z S : Matrix (Fin n) (Fin n) ℂ) (keep : Fin n → Fin n → Bool)
    (hZ : Z ∈ Matrix.unitaryGroup (Fin n) ℂ) (hH : spectralNorm (H - Z) ≤ q)
    (hS : spectralNorm S ≤ 2)
    (hdiscard : spectralNorm (entryMask keep (Z.conjTranspose * S * Z) -
      Z.conjTranspose * S * Z) ≤ 9 * d / 16) :
    spectralNorm (roundedMaskedLevelUpdateLeft b H keep S - Z.conjTranspose * S * Z) < d := by
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hσ0 : 0 < σ := lt_of_lt_of_le (Real.sqrt_pos.mpr hn0) hσ
  have hscaled : 128 * σ * q ≤ d := by
    have ht := (le_div_iff₀ (by positivity : 0 < 128 * σ)).mp hbudget
    nlinarith
  have hrootq := mul_le_mul_of_nonneg_right hσ hq
  have hterm : Real.sqrt (n : ℝ) * (16 * q) ≤ d / 8 := by nlinarith
  let X := Z.conjTranspose * S * Z
  let R := roundedSimilarityLeft b H S
  have hraw : spectralNorm (R - X) ≤ 16 * q :=
    (roundedSimilarityLeft_error hn b hb q hq hqsmall hprecision H Z S hZ hH hS).trans (by nlinarith)
  have hm : spectralNorm (entryMask keep (R - X)) ≤ d / 8 :=
    (spectralNorm_entryMask_le_sqrt_card_mul keep (R - X)).trans
      ((mul_le_mul_of_nonneg_left hraw (Real.sqrt_nonneg _)).trans hterm)
  have hid : roundedMaskedLevelUpdateLeft b H keep S - X =
      entryMask keep (R - X) + (entryMask keep X - X) := by
    dsimp [roundedMaskedLevelUpdateLeft, R]
    rw [entryMask_sub]
    abel
  rw [hid]
  have ht := spectralNorm_add_le (entryMask keep (R - X)) (entryMask keep X - X)
  linarith


end SchurFormal.LevelUpdate
