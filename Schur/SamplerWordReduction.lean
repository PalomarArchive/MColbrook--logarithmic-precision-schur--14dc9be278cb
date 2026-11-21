module

public import Schur.ExactRepresentation
public import Mathlib.Tactic

/-! Exact binade reduction from the native uniform word and its power.
The selector VM can supply 2^k≤j<2^(k+1), without reading Float as Nat. -/

public section
namespace SchurFormal

@[expose] noncomputable def samplerWordReduced (j k : ℕ) : ℝ :=
  (j : ℝ) / (2 : ℝ) ^ k

@[expose] def samplerWordExponent (k m : ℕ) : ℤ := (k : ℤ) - (m : ℤ)

theorem samplerWordReduced_bounds (j k m : ℕ) (hj : j < 2 ^ m)
    (hlo : 2 ^ k ≤ j) (hhi : j < 2 ^ (k + 1)) :
    1 ≤ samplerWordReduced j k ∧ samplerWordReduced j k < 2 ∧ k < m := by
  have hp : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hl : (2 : ℝ) ^ k ≤ (j : ℝ) := by exact_mod_cast hlo
  have hh : (j : ℝ) < (2 : ℝ) ^ (k + 1) := by exact_mod_cast hhi
  have hk : k < m := by
    by_contra h
    have hm : m ≤ k := by omega
    have hpow := pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hm
    omega
  refine ⟨?_, ?_, hk⟩
  · exact (le_div_iff₀ hp).mpr (by simpa using hl)
  · apply (div_lt_iff₀ hp).mpr
    rw [pow_succ] at hh
    nlinarith

theorem samplerWordReduced_identity (j k m : ℕ) :
    samplerWordReduced j k * (2 : ℝ) ^ samplerWordExponent k m =
      (j : ℝ) / (2 : ℝ) ^ m := by
  rw [samplerWordReduced, samplerWordExponent, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0),
    zpow_natCast, zpow_natCast]
  field_simp

theorem samplerWordReduced_exact (b : ℕ) (hb : 2 ≤ b) (m j k : ℕ)
    (hmb : m ≤ b) (hj : j < 2 ^ m) :
    realValue (roundBits b (samplerWordReduced j k)) = samplerWordReduced j k := by
  have hfit : (j : ℤ).natAbs < 2 ^ b := by
    simpa only [Int.natAbs_natCast] using hj.trans_le
      (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) hmb)
  simpa only [samplerWordReduced, Int.cast_natCast, zpow_neg, zpow_natCast,
    div_eq_mul_inv] using roundBits_exact_dyadic b hb (j : ℤ) (-(k : ℤ)) hfit

theorem samplerNatural_lt_powerTwo (m : ℕ) : m < 2 ^ m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    have hp : 0 < (2 : ℕ) ^ m := by positivity
    omega

theorem samplerWordExponent_exact (b : ℕ) (hb : 2 ≤ b) (m k : ℕ)
    (hmb : m ≤ b) (hkm : k ≤ m) :
    realValue (roundBits b ((samplerWordExponent k m : ℤ) : ℝ)) =
      ((samplerWordExponent k m : ℤ) : ℝ) := by
  have hfit : (samplerWordExponent k m).natAbs < 2 ^ b := by
    have he : (samplerWordExponent k m).natAbs ≤ m := by
      have heq : samplerWordExponent k m = -((m - k : ℕ) : ℤ) := by
        rw [samplerWordExponent, Int.natCast_sub hkm]
        ring
      rw [heq, Int.natAbs_neg, Int.natAbs_natCast]
      omega
    exact he.trans_lt (hmb.trans_lt (samplerNatural_lt_powerTwo b))
  exact roundBits_exact_integer b hb _ hfit

end SchurFormal
