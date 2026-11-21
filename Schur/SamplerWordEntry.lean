module

public import Schur.SamplerCoupledEntry
public import Schur.SamplerWordReduction
public import Mathlib.Data.Nat.Log

/-! Total finite sampler value from two already drawn words. The radial
cutoff is applied only to the first word, after both words are available.
No retry occurs. Operational bit consumption is verified separately. -/

public section
namespace SchurFormal

set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def samplerEndpoint (m j : ℕ) : ℝ :=
  (j : ℝ) / (2 : ℝ) ^ m

@[expose] def samplerWordBits (m : ℕ) : ℕ := 2 * m

@[expose] noncomputable def samplerWordEntry (b J ell m j₁ j₂ : ℕ) : Option ℂ :=
  if j₁ < 2 ^ m ∧ j₂ < 2 ^ m then
    if 2 * dyadicValue ell ≤ samplerEndpoint m j₁ ∧
        samplerEndpoint m j₁ ≤ 1 - 2 * dyadicValue ell then
      let k := Nat.log2 j₁
      let v := samplerWordReduced j₁ k
      let e := samplerWordExponent k m
      if 0 < -samplerRangeLog b J v e then
        some (samplerFiniteEntry b J v e (samplerEndpoint m j₂))
      else none
    else none
  else none

@[expose] noncomputable def samplerPrescribedWordEntry
    (b ell : ℕ) (ζ : ℝ) (j₁ j₂ : ℕ) : Option ℂ :=
  samplerWordEntry b (samplerSeriesCount ell ζ) ell
    (samplerUniformCount ell ζ) j₁ j₂

theorem samplerEndpoint_bounds (m j : ℕ) (hj : j < 2 ^ m) :
    0 ≤ samplerEndpoint m j ∧ samplerEndpoint m j < 1 := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hjr : (j : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast hj
  constructor
  · unfold samplerEndpoint; positivity
  · exact (div_lt_one hp).mpr hjr

theorem samplerWord_binade (j : ℕ) (hj : 0 < j) :
    2 ^ Nat.log2 j ≤ j ∧ j < 2 ^ (Nat.log2 j + 1) := by
  rw [Nat.log2_eq_log_two]
  exact ⟨Nat.pow_log_le_self 2 hj.ne',
    (Nat.log_lt_iff_lt_pow (by norm_num : 1 < (2 : ℕ)) hj.ne').mp
      (Nat.lt_succ_self _)⟩

theorem samplerWordEntry_reject_radial (b J ell m j₁ j₂ : ℕ)
    (h : ¬ (2 * dyadicValue ell ≤ samplerEndpoint m j₁ ∧
      samplerEndpoint m j₁ ≤ 1 - 2 * dyadicValue ell)) :
    samplerWordEntry b J ell m j₁ j₂ = none := by
  unfold samplerWordEntry
  split <;> simp [h]

theorem samplerWordEntry_prescribed (b : ℕ) (hb : 2 ≤ b)
    (ell : ℕ) (hell : 19 ≤ ell) (ζ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 4)
    (m j₁ j₂ : ℕ) (hj₁ : j₁ < 2 ^ m) (hj₂ : j₂ < 2 ^ m)
    (hrad0 : 2 * dyadicValue ell ≤ samplerEndpoint m j₁)
    (hrad1 : samplerEndpoint m j₁ ≤ 1 - 2 * dyadicValue ell)
    (hprecision : roundingUnit b ≤ ζ * dyadicValue ell /
      ((2 : ℝ) ^ 60 * ((ell : ℝ) + 1) ^ 2 *
        ((samplerSeriesCount ell ζ : ℝ) + 1) ^ 2)) :
    samplerWordEntry b (samplerSeriesCount ell ζ) ell m j₁ j₂ =
      some (samplerFiniteEntry b (samplerSeriesCount ell ζ)
        (samplerWordReduced j₁ (Nat.log2 j₁))
        (samplerWordExponent (Nat.log2 j₁) m) (samplerEndpoint m j₂)) ∧
      ‖samplerFiniteEntry b (samplerSeriesCount ell ζ)
        (samplerWordReduced j₁ (Nat.log2 j₁))
        (samplerWordExponent (Nat.log2 j₁) m) (samplerEndpoint m j₂) -
        Gaussian.boxMuller (samplerEndpoint m j₁, samplerEndpoint m j₂)‖ ≤ ζ / 16 := by
  have ha : 0 < dyadicValue ell := by unfold dyadicValue; positivity
  have hjpos : 0 < j₁ := by
    by_contra hn
    have hz : j₁ = 0 := by omega
    simp [hz, samplerEndpoint] at hrad0
    linarith
  obtain ⟨hlo, hhi⟩ := samplerWord_binade j₁ hjpos
  obtain ⟨hv, hv2, hkm⟩ := samplerWordReduced_bounds j₁ (Nat.log2 j₁) m hj₁ hlo hhi
  obtain ⟨hβ0, hβ1⟩ := samplerEndpoint_bounds m j₂ hj₂
  have hid := samplerWordReduced_identity j₁ (Nat.log2 j₁) m
  obtain ⟨hguard, herr⟩ := samplerFiniteEntry_prescribed b hb ell hell ζ hζ hζ1
    (samplerWordReduced j₁ (Nat.log2 j₁)) (samplerWordExponent (Nat.log2 j₁) m)
    (samplerEndpoint m j₂) hv hv2.le hβ0 hβ1.le
    (by simpa only [samplerEndpoint] using hid ▸ hrad0)
    (by simpa only [samplerEndpoint] using hid ▸ hrad1) hprecision
  constructor
  · simp [samplerWordEntry, hj₁, hj₂, hrad0, hrad1, hguard]
  · simpa only [hid, samplerEndpoint] using herr

end SchurFormal
