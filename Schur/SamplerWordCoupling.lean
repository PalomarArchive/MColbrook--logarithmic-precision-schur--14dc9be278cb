module

public import Schur.SamplerWordEntry

/-! Pointwise success of the total word sampler under the continuous
coupling event. This result does not identify the operational bit law. -/

public section
namespace SchurFormal
set_option backward.isDefEq.respectTransparency false

theorem samplerWordEntry_coupled (b : ℕ) (hb : 2 ≤ b)
    (ell : ℕ) (hell : 19 ≤ ell) (ζ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 4)
    (m j₁ j₂ : ℕ) (hj₁ : j₁ < 2 ^ m) (hj₂ : j₂ < 2 ^ m)
    (u α Δ : ℝ) (hu0 : 3 * dyadicValue ell ≤ u)
    (hu1 : u ≤ 1 - 3 * dyadicValue ell)
    (hxu : samplerEndpoint m j₁ ≤ u)
    (hΔrad : u - samplerEndpoint m j₁ ≤ Δ)
    (hΔang : |α - samplerEndpoint m j₂| ≤ Δ)
    (hΔ : Δ ≤ ζ * dyadicValue ell ^ 2 / 64)
    (hprecision : roundingUnit b ≤ ζ * dyadicValue ell /
      ((2 : ℝ) ^ 60 * ((ell : ℝ) + 1) ^ 2 *
        ((samplerSeriesCount ell ζ : ℝ) + 1) ^ 2)) :
    ∃ z : ℂ, samplerWordEntry b (samplerSeriesCount ell ζ) ell m j₁ j₂ = some z ∧
      ‖z - Gaussian.boxMuller (u, α)‖ ≤ ζ ∧
      ‖Gaussian.boxMuller (u, α)‖ ≤ (Nat.ceil (Real.sqrt (ell : ℝ)) : ℝ) := by
  let a := dyadicValue ell
  have ha : 0 < a := by dsimp [a, dyadicValue]; positivity
  have ha1 : a ≤ 1 / 4 := samplerDyadic_le_quarter ell (by omega)
  have hζa : ζ * a ≤ 1 := by
    have h := mul_le_mul hζ1 ha1 ha.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    nlinarith
  have hΔa : Δ ≤ a := by
    have h := mul_le_mul_of_nonneg_right hζa ha.le
    change Δ ≤ ζ * a ^ 2 / 64 at hΔ
    nlinarith
  have hxlo : 2 * a ≤ samplerEndpoint m j₁ := by
    change 3 * a ≤ u at hu0
    linarith
  have hjpos : 0 < j₁ := by
    by_contra hn
    have hz : j₁ = 0 := by omega
    simp [hz, samplerEndpoint] at hxlo
    linarith
  obtain ⟨hlo, hhi⟩ := samplerWord_binade j₁ hjpos
  obtain ⟨hv, hv2, _⟩ := samplerWordReduced_bounds j₁ (Nat.log2 j₁) m hj₁ hlo hhi
  obtain ⟨hβ0, hβ1⟩ := samplerEndpoint_bounds m j₂ hj₂
  have hid : samplerWordReduced j₁ (Nat.log2 j₁) *
      (2 : ℝ) ^ samplerWordExponent (Nat.log2 j₁) m = samplerEndpoint m j₁ :=
    samplerWordReduced_identity j₁ (Nat.log2 j₁) m
  obtain ⟨hr0, hr1, hg, he, hn⟩ := samplerFiniteEntry_coupled b hb ell hell ζ hζ hζ1
    (samplerWordReduced j₁ (Nat.log2 j₁)) (samplerWordExponent (Nat.log2 j₁) m)
    (samplerEndpoint m j₂) u α Δ hv hv2.le hβ0 hβ1.le hu0 hu1
    (by rwa [hid]) (by rwa [hid]) hΔang hΔ hprecision
  refine ⟨_, ?_, he, hn⟩
  rw [hid] at hr0 hr1
  simp [samplerWordEntry, hj₁, hj₂, hr0, hr1, hg]

end SchurFormal
