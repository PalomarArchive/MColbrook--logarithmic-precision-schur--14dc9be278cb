module

public import Schur.SamplerTaylorSummation
public import Schur.ExactRepresentation
public import Mathlib.Tactic

/-! One-pass cached term/sum evaluation of sine and cosine. The input
angle is stored at precision b, so the initial copies are exact. The
state transition matches the actual rounded Taylor recurrence. -/

public section

namespace SchurFormal

set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def samplerTaylorStates (b : ℕ) (x : ℝ) (offset : ℕ) : ℕ → ℝ × ℝ
  | 0 => (x ^ offset / ((offset.factorial : ℕ) : ℝ), x ^ offset / ((offset.factorial : ℕ) : ℝ))
  | j + 1 =>
    let old := samplerTaylorStates b x offset j
    let next := -samplerRoundedMulDiv b old.1 (qrRoundReal b (x ^ 2))
      ((((2 * j + offset + 1) * (2 * j + offset + 2) : ℕ)) : ℝ)
    (next, qrRoundReal b (old.2 + next))

@[expose] noncomputable def samplerRoundedTrig (b J : ℕ) (x : ℝ) (offset : ℕ) : ℝ :=
  if J = 0 then 0 else (samplerTaylorStates b x offset (J - 1)).2

theorem samplerTaylorBase_exact (b : ℕ) (hb : 2 ≤ b) (x : ℝ)
    (hx : qrRoundReal b x = x) (offset : ℕ) (ho : offset ≤ 1) :
    qrRoundReal b (x ^ offset / ((offset.factorial : ℕ) : ℝ)) =
      x ^ offset / ((offset.factorial : ℕ) : ℝ) := by
  have h1 : qrRoundReal b 1 = 1 := by
    simpa only [zpow_zero, qrRoundReal] using roundBits_exact_powerTwo b hb 0
  interval_cases offset <;> simpa using (by first | exact h1 | exact hx)

theorem samplerTaylorStates_term (b : ℕ) (x : ℝ) (offset j : ℕ) :
    (samplerTaylorStates b x offset j).1 = samplerRoundedTaylorTerm b x offset j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [samplerTaylorStates, samplerRoundedTaylorTerm, ih]

theorem samplerRoundedTaylorSum_succ (b : ℕ) (x : ℝ) (offset J : ℕ) :
    samplerRoundedTaylorSum b x offset (J + 1) =
      qrRoundReal b (samplerRoundedTaylorSum b x offset J + samplerRoundedTaylorTerm b x offset J) := by
  unfold samplerRoundedTaylorSum
  rw [List.ofFn_succ_last, samplerRoundedRealSum_append_one]
  rfl

theorem samplerTaylorStates_sum (b : ℕ) (hb : 2 ≤ b) (x : ℝ)
    (hx : qrRoundReal b x = x) (offset : ℕ) (ho : offset ≤ 1) (j : ℕ) :
    (samplerTaylorStates b x offset j).2 = samplerRoundedTaylorSum b x offset (j + 1) := by
  induction j with
  | zero =>
    rw [samplerRoundedTaylorSum_succ]
    simpa only [samplerTaylorStates, samplerRoundedTaylorTerm, samplerRoundedTaylorSum,
      List.ofFn_zero, samplerRoundedRealSum, List.reverse_nil, samplerRealSumAux, zero_add] using
      (samplerTaylorBase_exact b hb x hx offset ho).symm
  | succ j ih =>
    rw [samplerTaylorStates, samplerRoundedTaylorSum_succ]
    change qrRoundReal b ((samplerTaylorStates b x offset j).2 +
      -samplerRoundedMulDiv b (samplerTaylorStates b x offset j).1 (qrRoundReal b (x ^ 2))
        ((((2 * j + offset + 1) * (2 * j + offset + 2) : ℕ)) : ℝ)) = _
    rw [ih, samplerTaylorStates_term]
    rfl

theorem samplerRoundedTrig_eq_sum (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (x : ℝ)
    (hx : qrRoundReal b x = x) (offset : ℕ) (ho : offset ≤ 1) :
    samplerRoundedTrig b J x offset = samplerRoundedTaylorSum b x offset J := by
  by_cases hJ : J = 0
  · simp [hJ, samplerRoundedTrig, samplerRoundedTaylorSum, samplerRoundedRealSum, samplerRealSumAux]
  · rw [samplerRoundedTrig, if_neg hJ]
    have h := samplerTaylorStates_sum b hb x hx offset ho (J - 1)
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ J)] using h

theorem samplerRoundedTrig_roundoff (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (x : ℝ)
    (hx : qrRoundReal b x = x) (hangle : |x| ≤ 7) (offset : ℕ) (ho : offset ≤ 1)
    (hsmall : (J : ℝ) * roundingUnit b ≤ 1 / 64) :
    |samplerRoundedTrig b J x offset - samplerTrigSeries x offset J| ≤
      1048576 * ((J : ℝ) + 1) ^ 2 * roundingUnit b := by
  rw [samplerRoundedTrig_eq_sum b hb J x hx offset ho]
  exact samplerRoundedTaylorSum_error b hb x hangle offset ho J hsmall

theorem samplerRoundedTrig_cos_error (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (x : ℝ)
    (hx : qrRoundReal b x = x) (hangle : |x| ≤ 7) (hJ : 32 ≤ J)
    (hsmall : (J : ℝ) * roundingUnit b ≤ 1 / 64) :
    |samplerRoundedTrig b J x 0 - Real.cos x| ≤
      1048576 * ((J : ℝ) + 1) ^ 2 * roundingUnit b + (2 : ℝ) ^ (-(J : ℤ)) := by
  exact (abs_sub_le (samplerRoundedTrig b J x 0) (samplerTrigSeries x 0 J) (Real.cos x)).trans
    (add_le_add (samplerRoundedTrig_roundoff b hb J x hx hangle 0 (by omega) hsmall)
      (samplerCosSeries_error x hangle J hJ))

theorem samplerRoundedTrig_sin_error (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (x : ℝ)
    (hx : qrRoundReal b x = x) (hangle : |x| ≤ 7) (hJ : 32 ≤ J)
    (hsmall : (J : ℝ) * roundingUnit b ≤ 1 / 64) :
    |samplerRoundedTrig b J x 1 - Real.sin x| ≤
      1048576 * ((J : ℝ) + 1) ^ 2 * roundingUnit b + (2 : ℝ) ^ (-(J : ℤ)) := by
  exact (abs_sub_le (samplerRoundedTrig b J x 1) (samplerTrigSeries x 1 J) (Real.sin x)).trans
    (add_le_add (samplerRoundedTrig_roundoff b hb J x hx hangle 1 (by omega) hsmall)
      (samplerSinSeries_error x hangle J hJ))

end SchurFormal
