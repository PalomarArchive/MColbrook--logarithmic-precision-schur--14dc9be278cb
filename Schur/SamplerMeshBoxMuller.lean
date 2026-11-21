module

public import Schur.SamplerMeshRadial
public import Schur.SamplerPrescribed
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic

/-! The pointwise mesh estimate for ideal Box--Muller variables.
Only the radial coordinate is restricted. -/

public section
namespace SchurFormal

set_option backward.isDefEq.respectTransparency false

theorem samplerBoxMuller_polar (u α : ℝ) :
    Gaussian.boxMuller (u, α) =
      (Real.sqrt (-Real.log u) : ℂ) * samplerCircle (2 * Real.pi * α) := by
  simpa only [samplerIdealEndpoint, zpow_zero, mul_one] using
    (samplerIdealEndpoint_eq_boxMuller u 0 α).symm

theorem samplerBoxMuller_norm_le (ell : ℕ) (u α : ℝ)
    (hlo : dyadicValue ell ≤ u) (hhi : u ≤ 1 - dyadicValue ell) :
    ‖Gaussian.boxMuller (u, α)‖ ≤ (Nat.ceil (Real.sqrt (ell : ℝ)) : ℝ) := by
  have h := (samplerRadialLog_interval ell u hlo hhi).2
  rw [samplerBoxMuller_polar, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), samplerCircle_norm, mul_one]
  exact (Real.sqrt_le_sqrt h).trans (Nat.le_ceil _)

theorem samplerBoxMuller_mesh (ell : ℕ) (hell : 3 ≤ ell) (u v α β Δ : ℝ)
    (hv : dyadicValue ell ≤ v) (hvu : v ≤ u) (hu : u ≤ 1 - dyadicValue ell)
    (hΔ : u - v ≤ Δ) (hΔang : |α - β| ≤ Δ) :
    ‖Gaussian.boxMuller (u, α) - Gaussian.boxMuller (v, β)‖ ≤
      2 * Δ / dyadicValue ell ^ 2 := by
  let a := dyadicValue ell
  let H := (ell : ℝ) + 1
  let R := Real.sqrt (-Real.log u)
  let r := Real.sqrt (-Real.log v)
  let U := samplerCircle (2 * Real.pi * α)
  let V := samplerCircle (2 * Real.pi * β)
  have ha : 0 < a := by dsimp [a, dyadicValue]; positivity
  have ha1 : a ≤ 1 := (samplerDyadic_le_quarter ell (by omega)).trans (by norm_num)
  have hH : 1 ≤ H := by dsimp [H]; nlinarith [show (0 : ℝ) ≤ ell by positivity]
  have hΔ0 : 0 ≤ Δ := (sub_nonneg.mpr hvu).trans hΔ
  have hRu : R ≤ H := by
    have hlog := (samplerRadialLog_interval ell u (hv.trans hvu) hu).2
    apply Real.sqrt_le_iff.mpr
    exact ⟨by linarith, by dsimp [H]; nlinarith [show (0 : ℝ) ≤ ell by positivity]⟩
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hdiff : |R - r| ≤ Δ / a ^ 2 := by
    simpa only [R, r, abs_sub_comm] using samplerRadius_mesh a u v Δ ha ha1 hv hvu hu hΔ
  have hUV : ‖U - V‖ ≤ 13 * Δ := by
    have h := samplerCircle_lipschitz (2 * Real.pi * α) (2 * Real.pi * β)
    have hid : 2 * Real.pi * α - 2 * Real.pi * β = (2 * Real.pi) * (α - β) := by ring
    rw [hid, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at h
    have hw := mul_le_mul_of_nonneg_left hΔang (by positivity : 0 ≤ 4 * Real.pi)
    have hcoef : 4 * Real.pi ≤ 13 := by linarith [Real.pi_lt_d2]
    have hc := mul_le_mul_of_nonneg_right hcoef hΔ0
    dsimp [U, V]
    nlinarith
  have hid : (R : ℂ) * U - (r : ℂ) * V =
      ((R - r : ℝ) : ℂ) * V + (R : ℂ) * (U - V) := by push_cast; ring
  have h1 : ‖((R - r : ℝ) : ℂ) * V‖ ≤ Δ / a ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hV : ‖V‖ = 1 := samplerCircle_norm _
    rw [hV, mul_one]
    exact hdiff
  have h2 : ‖(R : ℂ) * (U - V)‖ ≤ H * (13 * Δ) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hR0]
    exact mul_le_mul hRu hUV (norm_nonneg _) (by linarith)
  have hcoef : 13 * H ≤ 1 / a ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos ha)).mpr
    exact samplerDyadic_angular_size ell hell
  have hweighted := mul_le_mul_of_nonneg_right hcoef hΔ0
  have h2final : ‖(R : ℂ) * (U - V)‖ ≤ Δ / a ^ 2 := by
    exact h2.trans (calc
      H * (13 * Δ) = (13 * H) * Δ := by ring
      _ ≤ (1 / a ^ 2) * Δ := hweighted
      _ = Δ / a ^ 2 := by ring)
  rw [samplerBoxMuller_polar, samplerBoxMuller_polar]
  change ‖(R : ℂ) * U - (r : ℂ) * V‖ ≤ 2 * Δ / a ^ 2
  rw [hid]
  have ht := norm_add_le (((R - r : ℝ) : ℂ) * V) ((R : ℂ) * (U - V))
  calc
    _ ≤ ‖((R - r : ℝ) : ℂ) * V‖ + ‖(R : ℂ) * (U - V)‖ := ht
    _ ≤ Δ / a ^ 2 + Δ / a ^ 2 := add_le_add h1 h2final
    _ = _ := by ring

end SchurFormal
