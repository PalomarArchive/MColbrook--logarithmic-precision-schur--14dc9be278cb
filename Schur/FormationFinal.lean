module

public import Schur.FormationNoise
public import Schur.MatrixEntrySharp
public import Mathlib.Tactic

/-! Initial regularisation against the original input, including input
rounding, finite sampling, square-root scaling and the final addition. -/

public section
namespace SchurFormal

@[expose] noncomputable def formationInput (b : ℕ) {n : ℕ} (γ : ℝ)
    (A Ghat : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  roundedMatrixAdd b (roundMatrix b A) (formationScale b γ Ghat)

theorem formationInput_error (b : ℕ) (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (A G Ghat : Matrix (Fin n) (Fin n) ℂ) (q σ W γ ζ : ℝ)
    (hA : spectralNorm A ≤ 1) (hq : q ≤ 1 / 4)
    (hD : (n : ℝ) ^ 2 * roundingUnit b ≤ q)
    (hσ : Real.sqrt (n : ℝ) ≤ σ) (hW : 1 ≤ W) (hγ : 0 ≤ γ)
    (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1 / 4)
    (hG : ∀ i j, ‖G i j‖ ≤ W) (hSample : ∀ i j, ‖Ghat i j - G i j‖ ≤ ζ) :
    spectralNorm (formationInput b γ A Ghat -
      (A + (((γ / Real.sqrt (n : ℝ) : ℝ) : ℂ) • G))) ≤
      32 * σ * (1 + γ * W) * q + γ * σ * ζ := by
  let s := Real.sqrt (n : ℝ)
  let X := roundMatrix b A
  let V := formationScale b γ Ghat
  let c : ℂ := ((γ / s : ℝ) : ℂ)
  have hu := (roundingUnit_pos b).le
  have hq0 : 0 ≤ q := (by positivity : 0 ≤ (n : ℝ) ^ 2 * roundingUnit b).trans hD
  have hW0 : 0 ≤ W := by linarith
  have hs1 : 1 ≤ s := (formationRoot_bounds b hb n hn).1
  have hs : 0 < s := by linarith
  have hσ1 : 1 ≤ σ := hs1.trans hσ
  have hσ0 : 0 ≤ σ := by linarith
  have hGhat : spectralNorm Ghat ≤ 2 * (n : ℝ) * W := by
    have he : ∀ i j, ‖Ghat i j‖ ≤ 2 * W := by
      intro i j
      have ht := norm_add_le (Ghat i j - G i j) (G i j)
      rw [sub_add_cancel] at ht
      have h1 := hG i j
      have h2 := hSample i j
      linarith
    have h := spectralNorm_le_card_mul_entry_bound Ghat (2 * W) (by positivity) he
    nlinarith
  obtain ⟨hV, hVE⟩ := formationScale_bounds b hb hn Ghat q σ W γ hq hD hσ hW hγ hGhat
  have hInput : spectralNorm (X - A) ≤ q := by
    have h := roundMatrix_error b hb A
    have hw := mul_le_mul hD hA (spectralNorm_nonneg A) hq0
    exact h.trans (by nlinarith)
  have hX : spectralNorm X ≤ 2 := by
    have ht := spectralNorm_add_le (X - A) A
    rw [sub_add_cancel] at ht
    nlinarith
  have hAdd : spectralNorm (formationInput b γ A Ghat - (X + V)) ≤
      q * (2 + 7 * σ * γ * W) := by
    have ht := roundedMatrixAdd_error b hb X V
    have hw := mul_le_mul hD (add_le_add hX hV)
      (add_nonneg (spectralNorm_nonneg X) (spectralNorm_nonneg V)) hq0
    exact ht.trans hw
  have hid : (X + V) - (A + c • Ghat) = (X - A) + (V - c • Ghat) := by abel
  have hPert : spectralNorm ((X + V) - (A + c • Ghat)) ≤ q + 13 * σ * γ * W * q := by
    rw [hid]
    have ht := spectralNorm_add_le (X - A) (V - c • Ghat)
    exact ht.trans (by linarith)
  have hRound := spectralNorm_difference_triangle (formationInput b γ A Ghat) (X + V) (A + c • Ghat)
  have hσq := mul_le_mul_of_nonneg_right hσ1 hq0
  have hBase : 0 ≤ σ * γ * W * q := by positivity
  have hArithmetic : spectralNorm (formationInput b γ A Ghat - (A + c • Ghat)) ≤
      32 * σ * (1 + γ * W) * q := by nlinarith
  have hSG : spectralNorm (Ghat - G) ≤ (n : ℝ) * ζ :=
    spectralNorm_le_card_mul_entry_bound (Ghat - G) ζ hζ hSample
  have hsq : s ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
  have hSampleError : spectralNorm ((A + c • Ghat) - (A + c • G)) ≤ γ * σ * ζ := by
    have heq : (A + c • Ghat) - (A + c • G) = c • (Ghat - G) := by rw [smul_sub]; abel
    rw [heq, spectralNorm_smul]
    have hc : ‖c‖ = γ / s := by
      change ‖((γ / s : ℝ) : ℂ)‖ = γ / s
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hγ hs.le)]
    rw [hc]
    have h1 := mul_le_mul_of_nonneg_left hSG (div_nonneg hγ hs.le)
    have h2 := mul_le_mul_of_nonneg_right hσ (by positivity : 0 ≤ γ * ζ)
    have hEq : (γ / s) * ((n : ℝ) * ζ) = γ * s * ζ := by
      rw [← hsq]
      field_simp
    rw [hEq] at h1
    nlinarith
  have ht := spectralNorm_difference_triangle (formationInput b γ A Ghat)
    (A + c • Ghat) (A + c • G)
  exact ht.trans (add_le_add hArithmetic hSampleError)

theorem formationInput_prescribed (b : ℕ) (hb : 2 ≤ b) {n : ℕ} (hn : 1 ≤ n)
    (A G Ghat : Matrix (Fin n) (Fin n) ℂ) (q σ W γ ζ ν : ℝ)
    (hA : spectralNorm A ≤ 1) (hq : q ≤ 1 / 4)
    (hD : (n : ℝ) ^ 2 * roundingUnit b ≤ q)
    (hσ : Real.sqrt (n : ℝ) ≤ σ) (hW : 1 ≤ W) (hγ : 0 < γ)
    (hζ : 0 ≤ ζ) (hζ1 : ζ ≤ 1 / 4) (hν : 0 < ν)
    (hG : ∀ i j, ‖G i j‖ ≤ W) (hSample : ∀ i j, ‖Ghat i j - G i j‖ ≤ ζ)
    (hformation : q ≤ ν / (64 * σ * (1 + γ * W)))
    (hsampling : ζ ≤ ν / (8 * γ * σ)) :
    spectralNorm (formationInput b γ A Ghat -
      (A + (((γ / Real.sqrt (n : ℝ) : ℝ) : ℂ) • G))) ≤ ν := by
  have herr := formationInput_error b hb hn A G Ghat q σ W γ ζ hA hq hD hσ hW hγ.le hζ hζ1 hG hSample
  have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  have hσ0 : 0 < σ := hs.trans_le hσ
  have hF := (le_div_iff₀ (by positivity : 0 < 64 * σ * (1 + γ * W))).mp hformation
  have hS := (le_div_iff₀ (by positivity : 0 < 8 * γ * σ)).mp hsampling
  nlinarith

end SchurFormal
