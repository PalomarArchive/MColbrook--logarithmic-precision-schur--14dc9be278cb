module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Scalar Newton iteration and the Cayley transform

The map `scalarNewton` is exactly the manuscript's `f(z) = (z + z⁻¹)/2`.
The Cayley and inverse-Cayley definitions use the displayed manuscript formulas.
The results here concern exact complex scalars. They do not assert matrix
functional-calculus estimates, floating-point stability, or a Schur algorithm.
-/

public section

namespace SchurFormal

@[expose] noncomputable def scalarNewton (z : ℂ) : ℂ := (z + z⁻¹) / 2

@[expose] noncomputable def scalarCayley (z : ℂ) : ℂ := (z - 1) / (z + 1)

@[expose] noncomputable def scalarInverseCayley (w : ℂ) : ℂ := (1 + w) / (1 - w)

theorem scalarNewton_neg (z : ℂ) : scalarNewton (-z) = -scalarNewton z := by
  simp only [scalarNewton, inv_neg]
  ring

theorem scalarNewton_iterate_neg (z : ℂ) (j : ℕ) :
    (scalarNewton^[j]) (-z) = -(scalarNewton^[j]) z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, scalarNewton_neg]

theorem one_sub_ne_zero_of_norm_lt_one (w : ℂ) (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  have hw1 : w = 1 := (sub_eq_zero.mp h).symm
  simpa [hw1] using hw

theorem one_add_ne_zero_of_norm_lt_one (w : ℂ) (hw : ‖w‖ < 1) : 1 + w ≠ 0 := by
  intro h
  have hwneg : w = -1 := by
    calc
      w = (1 + w) - 1 := by ring
      _ = -1 := by rw [h]; ring
  simpa [hwneg] using hw

theorem norm_pow_lt_one_of_norm_lt_one
    (w : ℂ) (hw : ‖w‖ < 1) (k : ℕ) (hk : k ≠ 0) : ‖w ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg w) hw hk

/-- The exact Newton map becomes squaring inside the unit Cayley disk. -/
theorem scalarNewton_inverseCayley (w : ℂ) (hw : ‖w‖ < 1) :
    scalarNewton (scalarInverseCayley w) = scalarInverseCayley (w ^ 2) := by
  have hm := one_sub_ne_zero_of_norm_lt_one w hw
  have hp := one_add_ne_zero_of_norm_lt_one w hw
  have hsq := one_sub_ne_zero_of_norm_lt_one (w ^ 2)
    (norm_pow_lt_one_of_norm_lt_one w hw 2 (by norm_num))
  dsimp [scalarNewton, scalarInverseCayley]
  field_simp [hm, hp, hsq]
  <;> ring

/-- This is an iteration identity, not an assumed convergence formula. -/
theorem scalarNewton_iterate_inverseCayley (w : ℂ) (hw : ‖w‖ < 1) (j : ℕ) :
    (scalarNewton^[j]) (scalarInverseCayley w) =
      scalarInverseCayley (w ^ (2 ^ j)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih,
      scalarNewton_inverseCayley (w ^ (2 ^ j))
        (norm_pow_lt_one_of_norm_lt_one w hw (2 ^ j) (by positivity))]
    have hexp : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
    rw [hexp, pow_mul]

theorem scalarInverseCayley_cayley (z : ℂ) (hz : z + 1 ≠ 0) :
    scalarInverseCayley (scalarCayley z) = z := by
  have hnum : 1 + (z - 1) / (z + 1) = (2 * z) / (z + 1) := by
    field_simp [hz]
    <;> ring
  have hden : 1 - (z - 1) / (z + 1) = 2 / (z + 1) := by
    field_simp [hz]
    <;> ring
  change (1 + (z - 1) / (z + 1)) / (1 - (z - 1) / (z + 1)) = z
  rw [hnum, hden]
  field_simp [hz]
  <;> ring

/-- The open right half-plane maps into the open unit disk. -/
theorem scalarCayley_norm_lt_one (z : ℂ) (hz : 0 < z.re) : ‖scalarCayley z‖ < 1 := by
  have hsq : ‖z - 1‖ ^ 2 < ‖z + 1‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.add_re,
      Complex.sub_im, Complex.add_im, Complex.one_re, Complex.one_im, sub_zero, add_zero]
    nlinarith
  have hnorm : ‖z - 1‖ < ‖z + 1‖ := by
    nlinarith [norm_nonneg (z - 1), norm_nonneg (z + 1)]
  have hden : 0 < ‖z + 1‖ := lt_of_le_of_lt (norm_nonneg (z - 1)) hnorm
  dsimp [scalarCayley]
  rw [norm_div]
  exact (div_lt_one hden).2 hnorm

/-- The positive-half-plane case of the manuscript's displayed Cayley formula. -/
theorem scalarNewton_iterate_formula (z : ℂ) (hz : 0 < z.re) (j : ℕ) :
    (scalarNewton^[j]) z =
      (1 + (scalarCayley z) ^ (2 ^ j)) / (1 - (scalarCayley z) ^ (2 ^ j)) := by
  have hden : z + 1 ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  calc
    (scalarNewton^[j]) z = (scalarNewton^[j]) (scalarInverseCayley (scalarCayley z)) :=
      congrArg (scalarNewton^[j]) (scalarInverseCayley_cayley z hden).symm
    _ = scalarInverseCayley ((scalarCayley z) ^ (2 ^ j)) :=
      scalarNewton_iterate_inverseCayley (scalarCayley z) (scalarCayley_norm_lt_one z hz) j
    _ = _ := rfl

theorem scalarInverseCayley_sub_one (w : ℂ) (hw : ‖w‖ < 1) :
    scalarInverseCayley w - 1 = 2 * w / (1 - w) := by
  dsimp [scalarInverseCayley]
  field_simp [one_sub_ne_zero_of_norm_lt_one w hw]
  <;> ring

/-- The scalar rational error bound used before the fixed Cayley iteration count. -/
theorem scalarInverseCayley_error_le (w : ℂ) (hw : ‖w‖ < 1) :
    ‖scalarInverseCayley w - 1‖ ≤ 2 * ‖w‖ / (1 - ‖w‖) := by
  rw [scalarInverseCayley_sub_one w hw, norm_div, norm_mul]
  rw [Complex.norm_two]
  have htri : (1 : ℝ) ≤ ‖1 - w‖ + ‖w‖ := by
    calc
      (1 : ℝ) = ‖(1 - w) + w‖ := by simp
      _ ≤ ‖1 - w‖ + ‖w‖ := norm_add_le _ _
  have hlower : 1 - ‖w‖ ≤ ‖1 - w‖ := by linarith
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) hlower

/-- Exact scalar Newton error expressed in the double-exponential Cayley power. -/
theorem scalarNewton_iterate_error_le (z : ℂ) (hz : 0 < z.re) (j : ℕ) :
    ‖(scalarNewton^[j]) z - 1‖ ≤
      2 * ‖scalarCayley z‖ ^ (2 ^ j) / (1 - ‖scalarCayley z‖ ^ (2 ^ j)) := by
  have hw := scalarCayley_norm_lt_one z hz
  have hpow := norm_pow_lt_one_of_norm_lt_one (scalarCayley z) hw (2 ^ j) (by positivity)
  rw [scalarNewton_iterate_formula z hz j]
  simpa only [scalarInverseCayley, norm_pow] using
    scalarInverseCayley_error_le ((scalarCayley z) ^ (2 ^ j)) hpow

end SchurFormal
