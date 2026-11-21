module

public import Schur.SignBudgets
public import Schur.SamplerRoundedPi
public import Mathlib.Tactic

/-! The sampler's actual ceiling counts and precision inequalities.
These estimates do not supply uniform/integer exact representability,
which is a separate requirement of the selected mantissa length. -/

public section

namespace SchurFormal

@[expose] noncomputable def samplerSeriesCount (ell : ℕ) (ζ : ℝ) : ℕ :=
  32 + Nat.ceil (Real.log ((2 : ℝ) ^ 16 * ((ell : ℝ) + 1) /
    (ζ * dyadicValue ell)) / Real.log 2)

@[expose] noncomputable def samplerUniformCount (ell : ℕ) (ζ : ℝ) : ℕ :=
  Nat.ceil (Real.log (64 / (ζ * dyadicValue ell ^ 2)) / Real.log 2)

theorem samplerSeriesCount_ge32 (ell : ℕ) (ζ : ℝ) :
    32 ≤ samplerSeriesCount ell ζ := by unfold samplerSeriesCount; omega

theorem samplerSeriesCount_tail (ell : ℕ) (ζ : ℝ) (hζ : 0 < ζ) :
    (2 : ℝ) ^ (-((samplerSeriesCount ell ζ : ℕ) : ℤ)) ≤
      ζ * dyadicValue ell / ((2 : ℝ) ^ 48 * ((ell : ℝ) + 1)) := by
  let H := (ell : ℝ) + 1
  let a := dyadicValue ell
  let k := Nat.ceil (Real.log ((2 : ℝ) ^ 16 * H / (ζ * a)) / Real.log 2)
  have hH : 0 < H := by dsimp [H]; positivity
  have ha : 0 < a := by dsimp [a, dyadicValue]; positivity
  have h := precisionCeiling_sufficient ((2 : ℝ) ^ 16 * H) (ζ * a)
    (by positivity) (mul_pos hζ ha) k le_rfl
  have he : (2 : ℝ) ^ (-((samplerSeriesCount ell ζ : ℕ) : ℤ)) =
      (2 : ℝ) ^ (-32 : ℤ) * (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    change -((32 + k : ℕ) : ℤ) = -32 + -(k : ℤ)
    push_cast
    ring
  apply (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ 48 * ((ell : ℝ) + 1))).mpr
  rw [he]
  have hid : ((2 : ℝ) ^ (-32 : ℤ) * (2 : ℝ) ^ (-(k : ℤ))) *
      ((2 : ℝ) ^ 48 * ((ell : ℝ) + 1)) =
      (2 : ℝ) ^ 16 * H * (2 : ℝ) ^ (-(k : ℤ)) := by
    norm_num [H]
    ring
  rw [hid]
  exact h

theorem samplerUniformCount_mesh (ell : ℕ) (ζ : ℝ) (hζ : 0 < ζ) :
    (2 : ℝ) ^ (-((samplerUniformCount ell ζ : ℕ) : ℤ)) ≤ ζ * dyadicValue ell ^ 2 / 64 := by
  have ha : 0 < dyadicValue ell := by unfold dyadicValue; positivity
  have h := precisionCeiling_sufficient (64 : ℝ) (ζ * dyadicValue ell ^ 2)
    (by norm_num) (by positivity) (samplerUniformCount ell ζ) le_rfl
  linarith

theorem samplerPrecision_scaled (u H ζ a : ℝ) (J : ℕ)
    (hu : 0 ≤ u) (hH : 1 ≤ H) (hζ : 0 < ζ) (ha : 0 < a)
    (hζa : ζ * a ≤ 1)
    (hprecision : u ≤ ζ * a / ((2 : ℝ) ^ 60 * H ^ 2 * ((J : ℝ) + 1) ^ 2)) :
    u * ((J : ℝ) + 1) ^ 2 ≤ 1 / (2 : ℝ) ^ 60 := by
  have hmul := (le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ 60 * H ^ 2 * ((J : ℝ) + 1) ^ 2)).mp hprecision
  have hH2 : 1 ≤ H ^ 2 := by nlinarith
  have hw := mul_le_mul_of_nonneg_right hH2 (by positivity : (0 : ℝ) ≤ u * ((J : ℝ) + 1) ^ 2)
  norm_num at hmul ⊢
  nlinarith

theorem samplerPrecision_basic (u : ℝ) (J : ℕ) (hu : 0 ≤ u)
    (hscaled : u * ((J : ℝ) + 1) ^ 2 ≤ 1 / (2 : ℝ) ^ 60) :
    u ≤ 1 / 64 ∧ (J : ℝ) * u ≤ 1 / 64 ∧ (J : ℝ) ^ 2 * u ≤ 1 / 64 := by
  have hJ : (0 : ℝ) ≤ J := by positivity
  have h1 : 1 ≤ ((J : ℝ) + 1) ^ 2 := by nlinarith
  have h2 : (J : ℝ) ≤ ((J : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg (J : ℝ)]
  have h3 : (J : ℝ) ^ 2 ≤ ((J : ℝ) + 1) ^ 2 := by nlinarith
  have hw1 := mul_le_mul_of_nonneg_right h1 hu
  have hw2 := mul_le_mul_of_nonneg_right h2 hu
  have hw3 := mul_le_mul_of_nonneg_right h3 hu
  norm_num at hscaled
  constructor
  · nlinarith
  constructor <;> nlinarith

end SchurFormal
