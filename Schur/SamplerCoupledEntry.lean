module

public import Schur.SamplerMeshBoxMuller
public import Mathlib.Tactic

/-! Pointwise coupling to the ideal continuous Box--Muller variable on
the radius-only good interval. Finite uniform laws and VM execution
are supplied separately. -/

public section
namespace SchurFormal

set_option backward.isDefEq.respectTransparency false

theorem samplerFiniteEntry_coupled (b : ℕ) (hb : 2 ≤ b) (ell : ℕ) (hell : 19 ≤ ell)
    (ζ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 4) (v : ℝ) (e : ℤ) (β u α Δ : ℝ)
    (hv : 1 ≤ v) (hv2 : v ≤ 2) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hu0 : 3 * dyadicValue ell ≤ u) (hu1 : u ≤ 1 - 3 * dyadicValue ell)
    (hxu : v * (2 : ℝ) ^ e ≤ u) (hΔrad : u - v * (2 : ℝ) ^ e ≤ Δ)
    (hΔang : |α - β| ≤ Δ) (hΔ : Δ ≤ ζ * dyadicValue ell ^ 2 / 64)
    (hprecision : roundingUnit b ≤ ζ * dyadicValue ell /
      ((2 : ℝ) ^ 60 * ((ell : ℝ) + 1) ^ 2 *
        ((samplerSeriesCount ell ζ : ℝ) + 1) ^ 2)) :
    2 * dyadicValue ell ≤ v * (2 : ℝ) ^ e ∧
      v * (2 : ℝ) ^ e ≤ 1 - 2 * dyadicValue ell ∧
      0 < -samplerRangeLog b (samplerSeriesCount ell ζ) v e ∧
      ‖samplerFiniteEntry b (samplerSeriesCount ell ζ) v e β -
        Gaussian.boxMuller (u, α)‖ ≤ ζ ∧
      ‖Gaussian.boxMuller (u, α)‖ ≤ (Nat.ceil (Real.sqrt (ell : ℝ)) : ℝ) := by
  let a := dyadicValue ell
  let x := v * (2 : ℝ) ^ e
  have ha : 0 < a := by dsimp [a, dyadicValue]; positivity
  have ha1 : a ≤ 1 / 4 := samplerDyadic_le_quarter ell (by omega)
  have hζa : ζ * a ≤ 1 := by
    have h := mul_le_mul hζ1 ha1 ha.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    nlinarith
  have hΔa : Δ ≤ a := by
    have hw := mul_le_mul_of_nonneg_right hζa ha.le
    change Δ ≤ ζ * a ^ 2 / 64 at hΔ
    nlinarith
  have hxlo : 2 * a ≤ x := by
    change 3 * a ≤ u at hu0
    change u - x ≤ Δ at hΔrad
    linarith
  have hxhi : x ≤ 1 - 2 * a := by
    change x ≤ u at hxu
    change u ≤ 1 - 3 * a at hu1
    linarith
  obtain ⟨hguard, herr⟩ := samplerFiniteEntry_prescribed b hb ell hell ζ hζ hζ1
    v e β hv hv2 hβ0 hβ1 hxlo hxhi hprecision
  have hmesh := samplerBoxMuller_mesh ell (by omega) u x α β Δ
    (by linarith) hxu (by change u ≤ 1 - 3 * a at hu1; linarith) hΔrad hΔang
  have hmeshsmall : 2 * Δ / a ^ 2 ≤ ζ / 32 := by
    apply (div_le_iff₀ (sq_pos_of_pos ha)).mpr
    change Δ ≤ ζ * a ^ 2 / 64 at hΔ
    nlinarith
  have hmesh' : ‖Gaussian.boxMuller (x, β) - Gaussian.boxMuller (u, α)‖ ≤ ζ / 32 := by
    rw [norm_sub_rev]
    exact hmesh.trans hmeshsmall
  have ht := samplerNorm_sub_triangle
    (samplerFiniteEntry b (samplerSeriesCount ell ζ) v e β)
    (Gaussian.boxMuller (x, β)) (Gaussian.boxMuller (u, α))
  have hnorm := samplerBoxMuller_norm_le ell u α
    (by change 3 * a ≤ u at hu0; linarith)
    (by change u ≤ 1 - 3 * a at hu1; linarith)
  exact ⟨hxlo, hxhi, hguard, by nlinarith, hnorm⟩

end SchurFormal
