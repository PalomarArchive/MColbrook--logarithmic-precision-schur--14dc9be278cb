module

public import Schur.SamplerRepresentability
public import Schur.SamplerRadialDomain

/-! Exact radial cutoff comparisons at the prescribed word precision. -/

public section
namespace SchurFormal

theorem roundBits_exact_one_sub_dyadic (b e : ℕ) (hb : 2 ≤ b) (heb : e ≤ b) :
    realValue (roundBits b (1 - (2 : ℝ) ^ (-(e : ℤ)))) =
      1 - (2 : ℝ) ^ (-(e : ℤ)) := by
  have hp : 0 < (2 : ℕ) ^ e := by positivity
  have hsig : (((2 ^ e - 1 : ℕ) : ℤ)).natAbs < 2 ^ b := by
    simp only [Int.natAbs_natCast]
    exact (Nat.sub_lt hp (by decide : 0 < (1 : ℕ))).trans_le
      (pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) heb)
  have hid : ((2 ^ e - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (-(e : ℤ)) =
      1 - (2 : ℝ) ^ (-(e : ℤ)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
      zpow_neg, zpow_natCast]
    field_simp
  rw [← hid]
  exact_mod_cast roundBits_exact_dyadic b hb ((2 ^ e - 1 : ℕ) : ℤ) (-(e : ℤ)) hsig

theorem samplerUniformCount_gt_ell (ell : ℕ) (hell : 2 ≤ ell)
    (ζ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 4) :
    ell < samplerUniformCount ell ζ := by
  let a := dyadicValue ell
  have ha : 0 < a := by dsimp [a, dyadicValue]; positivity
  have ha1 : a ≤ 1 / 4 := samplerDyadic_le_quarter ell hell
  have hζa : ζ * a ≤ 1 := by
    have h := mul_le_mul hζ1 ha1 ha.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    nlinarith
  have hw := mul_le_mul_of_nonneg_right hζa ha.le
  have hm := samplerUniformCount_mesh ell ζ hζ
  by_contra hn
  have hmle : samplerUniformCount ell ζ ≤ ell := by omega
  have hp := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (show -(ell : ℤ) ≤ -(samplerUniformCount ell ζ : ℤ) by omega)
  change a ≤ _ at hp
  change (2 : ℝ) ^ (-(samplerUniformCount ell ζ : ℤ)) ≤ ζ * a ^ 2 / 64 at hm
  nlinarith

theorem roundBits_exact_samplerCutoffs (b : ℕ) (hb : 2 ≤ b)
    (ell : ℕ) (hell : 2 ≤ ell) (ζ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 4)
    (hmb : samplerUniformCount ell ζ ≤ b) :
    realValue (roundBits b (2 * dyadicValue ell)) = 2 * dyadicValue ell ∧
      realValue (roundBits b (1 - 2 * dyadicValue ell)) = 1 - 2 * dyadicValue ell := by
  have heb : ell - 1 ≤ b := by have h := samplerUniformCount_gt_ell ell hell ζ hζ hζ1; omega
  have hid : 2 * dyadicValue ell = (2 : ℝ) ^ (-((ell - 1 : ℕ) : ℤ)) := by
    unfold dyadicValue
    rw [show -((ell - 1 : ℕ) : ℤ) = 1 + -(ell : ℤ) by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  rw [hid]
  exact ⟨roundBits_exact_powerTwo b hb _, roundBits_exact_one_sub_dyadic b (ell - 1) hb heb⟩

end SchurFormal
