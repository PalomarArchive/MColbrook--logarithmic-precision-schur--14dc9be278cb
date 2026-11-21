module

public import Schur.FormationScalar
public import Schur.MatrixRounding
public import Mathlib.Tactic

/-! Actual rounded noise division and scaling in initial formation. -/

public section
namespace SchurFormal

@[expose] noncomputable def formationDivide (b : ℕ) {n : ℕ}
    (G : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  roundMatrix b (((1 / formationRoot b n : ℝ) : ℂ) • G)

@[expose] noncomputable def formationScale (b : ℕ) {n : ℕ} (γ : ℝ)
    (G : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  roundMatrix b ((γ : ℂ) • formationDivide b G)

theorem spectralNorm_difference_triangle {n : ℕ}
    (A B C : Matrix (Fin n) (Fin n) ℂ) :
    spectralNorm (A - C) ≤ spectralNorm (A - B) + spectralNorm (B - C) := by
  have h := spectralNorm_add_le (A - B) (B - C)
  have he : (A - B) + (B - C) = A - C := by abel
  rwa [he] at h

theorem formationDivide_bounds (b : ℕ) (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (G : Matrix (Fin n) (Fin n) ℂ) (q σ W : ℝ)
    (hq : q ≤ 1 / 4) (hD : (n : ℝ) ^ 2 * roundingUnit b ≤ q)
    (hσ : Real.sqrt (n : ℝ) ≤ σ) (hW : 1 ≤ W)
    (hG : spectralNorm G ≤ 2 * (n : ℝ) * W) :
    spectralNorm (formationDivide b G) ≤ 5 * σ * W ∧
      spectralNorm (formationDivide b G - (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) • G)) ≤
        8 * σ * W * q := by
  let s := Real.sqrt (n : ℝ)
  let r := formationRoot b n
  let P := (((1 / r : ℝ) : ℂ) • G)
  let T := (((1 / s : ℝ) : ℂ) • G)
  have hu := (roundingUnit_pos b).le
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have huq : roundingUnit b ≤ q := by
    have h := mul_le_mul_of_nonneg_right hn2 hu
    nlinarith
  have hq0 : 0 ≤ q := hu.trans huq
  obtain ⟨hs1, hr, hinv, hrec⟩ := formationRoot_bounds b hb n hn
  have hs : 0 < s := by change 1 ≤ s at hs1; linarith
  have hσ0 : 0 ≤ σ := by change s ≤ σ at hσ; linarith
  have hW0 : 0 ≤ W := by linarith
  have hGdiv : spectralNorm G / s ≤ 2 * σ * W := by
    apply (div_le_iff₀ hs).mpr
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ n by positivity)
    have hw := mul_le_mul_of_nonneg_right hσ (by positivity : 0 ≤ s * W)
    change s ^ 2 = (n : ℝ) at hsq
    nlinarith
  have hPn : spectralNorm P ≤ 4 * σ * W := by
    rw [spectralNorm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hr)]
    calc
      _ ≤ (2 / s) * spectralNorm G := mul_le_mul_of_nonneg_right hinv (spectralNorm_nonneg G)
      _ = 2 * (spectralNorm G / s) := by ring
      _ ≤ _ := by nlinarith
  have hround : spectralNorm (formationDivide b G - P) ≤ 4 * σ * W * q := by
    have h := roundMatrix_error b hb P
    have hw := mul_le_mul hD hPn (spectralNorm_nonneg P) hq0
    exact h.trans (by nlinarith)
  have hPT : spectralNorm (P - T) ≤ 4 * σ * W * q := by
    have hid : P - T = (((1 / r - 1 / s : ℝ) : ℂ) • G) := by
      simpa only [P, T, ← Complex.ofReal_sub] using
        (sub_smul (((1 / r : ℝ) : ℂ)) (((1 / s : ℝ) : ℂ)) G).symm
    rw [hid, spectralNorm_smul, Complex.norm_real, Real.norm_eq_abs]
    calc
      _ ≤ (2 * roundingUnit b / s) * spectralNorm G :=
        mul_le_mul_of_nonneg_right hrec (spectralNorm_nonneg G)
      _ = 2 * roundingUnit b * (spectralNorm G / s) := by ring
      _ ≤ 4 * σ * W * roundingUnit b := by nlinarith [mul_le_mul_of_nonneg_left hGdiv (by positivity : 0 ≤ 2 * roundingUnit b)]
      _ ≤ _ := mul_le_mul_of_nonneg_left huq (by positivity : 0 ≤ 4 * σ * W)
  have hNorm := spectralNorm_add_le (formationDivide b G - P) P
  rw [sub_add_cancel] at hNorm
  have hw := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 4 * σ * W)
  have hErr := spectralNorm_difference_triangle (formationDivide b G) P T
  exact ⟨by nlinarith, by nlinarith⟩

theorem formationScale_bounds (b : ℕ) (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (G : Matrix (Fin n) (Fin n) ℂ) (q σ W γ : ℝ)
    (hq : q ≤ 1 / 4) (hD : (n : ℝ) ^ 2 * roundingUnit b ≤ q)
    (hσ : Real.sqrt (n : ℝ) ≤ σ) (hW : 1 ≤ W) (hγ : 0 ≤ γ)
    (hG : spectralNorm G ≤ 2 * (n : ℝ) * W) :
    spectralNorm (formationScale b γ G) ≤ 7 * σ * γ * W ∧
      spectralNorm (formationScale b γ G - (((γ / Real.sqrt (n : ℝ) : ℝ) : ℂ) • G)) ≤
        13 * σ * γ * W * q := by
  obtain ⟨hDiv, hDivErr⟩ := formationDivide_bounds b hb hn G q σ W hq hD hσ hW hG
  have hu := (roundingUnit_pos b).le
  have hq0 : 0 ≤ q := (by positivity : 0 ≤ (n : ℝ) ^ 2 * roundingUnit b).trans hD
  have hσ0 : 0 ≤ σ := (Real.sqrt_nonneg _).trans hσ
  have hW0 : 0 ≤ W := by linarith
  let D := formationDivide b G
  let T := (((1 / Real.sqrt (n : ℝ) : ℝ) : ℂ) • G)
  have hγn : ‖(γ : ℂ)‖ = γ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hγ]
  have hScale : spectralNorm ((γ : ℂ) • D) ≤ 5 * σ * γ * W := by
    rw [spectralNorm_smul, hγn]
    have h := mul_le_mul_of_nonneg_left hDiv hγ
    nlinarith
  have hround : spectralNorm (formationScale b γ G - (γ : ℂ) • D) ≤ 5 * σ * γ * W * q := by
    have h := roundMatrix_error b hb ((γ : ℂ) • D)
    have hw := mul_le_mul hD hScale (spectralNorm_nonneg _) hq0
    exact h.trans (by nlinarith)
  have hdiff : spectralNorm ((γ : ℂ) • D - (γ : ℂ) • T) ≤ 8 * σ * γ * W * q := by
    rw [← smul_sub, spectralNorm_smul, hγn]
    have h := mul_le_mul_of_nonneg_left hDivErr hγ
    nlinarith
  have hRef : (γ : ℂ) • T = (((γ / Real.sqrt (n : ℝ) : ℝ) : ℂ) • G) := by
    dsimp [T]
    rw [smul_smul]
    congr 1
    push_cast
    ring
  have ht := spectralNorm_difference_triangle (formationScale b γ G) ((γ : ℂ) • D) ((γ : ℂ) • T)
  rw [hRef] at ht hdiff
  have hnrm := spectralNorm_add_le (formationScale b γ G - (γ : ℂ) • D) ((γ : ℂ) • D)
  rw [sub_add_cancel] at hnrm
  have hw := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 5 * σ * γ * W)
  have hbase : 0 ≤ σ * γ * W := by positivity
  exact ⟨by nlinarith, by nlinarith⟩

end SchurFormal
