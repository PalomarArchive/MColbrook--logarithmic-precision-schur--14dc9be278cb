module

public import Schur.SamplerTaylorRoundoff
public import Schur.SamplerTaylorWeight
public import Schur.SamplerRealSummation
public import Mathlib.Tactic

/-! A rounded left-to-right sum of the actual rounded Taylor terms.
The following cache refinement identifies this expression with one pass
through the term/sum state. No exact-series evaluation is assumed. -/

public section

namespace SchurFormal

set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def samplerRoundedTaylorSum (b : ℕ) (x : ℝ) (offset J : ℕ) : ℝ :=
  samplerRoundedRealSum b (List.ofFn (fun j : Fin J => samplerRoundedTaylorTerm b x offset j.val))

theorem samplerTaylorTerm_sum (x : ℝ) (offset J : ℕ) :
    (∑ j : Fin J, samplerTaylorTerm x offset j.val) = samplerTrigSeries x offset J := by
  rw [Fin.sum_univ_eq_sum_range]
  rfl

theorem samplerRoundedTaylorSum_error (b : ℕ) (hb : 2 ≤ b) (x : ℝ) (hx : |x| ≤ 7)
    (offset : ℕ) (ho : offset ≤ 1) (J : ℕ)
    (hsmall : (J : ℝ) * roundingUnit b ≤ 1 / 64) :
    |samplerRoundedTaylorSum b x offset J - samplerTrigSeries x offset J| ≤
      1048576 * ((J : ℝ) + 1) ^ 2 * roundingUnit b := by
  let u := roundingUnit b
  let W := samplerTaylorWeight x offset J
  let a : Fin J → ℝ := fun j => samplerRoundedTaylorTerm b x offset j.val
  let f : Fin J → ℝ := fun j => samplerTaylorTerm x offset j.val
  have hu : 0 ≤ u := (roundingUnit_pos b).le
  have hW : 0 ≤ W := samplerTaylorWeight_nonneg x offset J
  have hWb : W ≤ 2048 := samplerTaylorWeight_bound x hx offset J ho
  have he : ∀ j : Fin J, |a j - f j| ≤ 6 * (J : ℝ) * u * samplerTaylorMagnitude x offset j.val := by
    intro j
    exact (samplerRoundedTaylorTerm_error b hb x offset J j.val (by omega) hsmall).1
  have hn : ∀ j : Fin J, |a j| ≤ 2 * samplerTaylorMagnitude x offset j.val := by
    intro j
    exact (samplerRoundedTaylorTerm_error b hb x offset J j.val (by omega) hsmall).2
  have hSumNorm : (∑ j, |a j|) ≤ 2 * W := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j hj => hn j)
    simpa only [Finset.mul_sum, W, samplerTaylorWeight] using h
  have hInput : |(∑ j, a j) - ∑ j, f j| ≤ 6 * (J : ℝ) * u * W := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ j, |a j - f j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin J, 6 * (J : ℝ) * u * samplerTaylorMagnitude x offset j.val :=
        Finset.sum_le_sum (fun j hj => he j)
      _ = _ := by rw [← Finset.mul_sum]; rfl
  have hRound := samplerRoundedRealSum_ofFn_error b hb J a (hsmall.trans (by norm_num))
  have hRound' : |samplerRoundedTaylorSum b x offset J - ∑ j, a j| ≤
      8 * (J : ℝ) * u * W := by
    have hw := mul_le_mul_of_nonneg_left hSumNorm (by positivity : (0 : ℝ) ≤ 4 * J * u)
    exact hRound.trans (by dsimp [u] at *; nlinarith)
  have ht := abs_sub_le (samplerRoundedTaylorSum b x offset J) (∑ j, a j) (∑ j, f j)
  have hWeight := mul_le_mul_of_nonneg_left hWb (by positivity : (0 : ℝ) ≤ 14 * J * u)
  have hJ : (J : ℝ) ≤ ((J : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg (J : ℝ)]
  have hJw := mul_le_mul_of_nonneg_right hJ hu
  have huJ : 0 ≤ ((J : ℝ) + 1) ^ 2 * u := by positivity
  change |samplerRoundedTaylorSum b x offset J - samplerTrigSeries x offset J| ≤ _
  rw [← samplerTaylorTerm_sum x offset J]
  change |samplerRoundedTaylorSum b x offset J - ∑ j, f j| ≤ _
  dsimp [u] at *
  nlinarith

end SchurFormal
