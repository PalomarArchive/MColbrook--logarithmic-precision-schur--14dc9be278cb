module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Algebra in the squared-logarithm work estimate

These results justify the aggregation of block costs and capped counters.
They do not establish the counters or the costs of a concrete machine program.
-/

public section

namespace SchurFormal

/-- Cubic work over a partition is bounded by the cube of its total size. -/
theorem cubicPartitionBound (sizes : List ℕ) :
    (sizes.map (fun m => m ^ 3)).sum ≤ sizes.sum ^ 3 := by
  induction sizes with
  | nil => simp
  | cons m ms ih =>
    simp only [List.map_cons, List.sum_cons]
    have hbinomial : (m + ms.sum) ^ 3 =
        m ^ 3 + ms.sum ^ 3 + (3 * m ^ 2 * ms.sum + 3 * m * ms.sum ^ 2) := by ring
    rw [hbinomial]
    exact (add_le_add le_rfl ih).trans (Nat.le_add_right _ _)

/-- A level whose block orders sum to n has at most n cubed units of cubic work. -/
theorem cubicLevelBound (sizes : List ℕ) (n : ℕ) (hpartition : sizes.sum = n) :
    (sizes.map (fun m => m ^ 3)).sum ≤ n ^ 3 := by
  simpa only [hpartition] using cubicPartitionBound sizes

/-- The two cost terms displayed in the manuscript, before constant factors. -/
@[expose] def cappedNumericalWork (n D N J mU : ℝ) : ℝ :=
  n ^ 3 * D * (N + 1) + n ^ 2 * (D + 1) * (J + mU)

/-- Linear deterministic caps imply a quadratic logarithmic factor.

The hypotheses refer only to the separate counters. In an application they
must be proved for every execution, including an exceptional return.
-/
theorem cappedNumericalWork_le
    (n L a D N J mU : ℝ)
    (hn : 1 ≤ n) (hL : 1 ≤ L) (ha : 1 ≤ a)
    (hD0 : 0 ≤ D) (hN0 : 0 ≤ N) (hJ0 : 0 ≤ J) (hm0 : 0 ≤ mU)
    (hD : D ≤ a * L) (hN : N ≤ a * L)
    (hJ : J ≤ a * L) (hm : mU ≤ a * L) :
    cappedNumericalWork n D N J mU ≤ 3 * a * (a + 1) * n ^ 3 * L ^ 2 := by
  have hn0 : 0 ≤ n := by linarith
  have hL0 : 0 ≤ L := by linarith
  have ha0 : 0 ≤ a := by linarith
  have hN1 : N + 1 ≤ (a + 1) * L := by nlinarith
  have hD1 : D + 1 ≤ (a + 1) * L := by nlinarith
  have hJm : J + mU ≤ 2 * a * L := by linarith
  have hn23 : n ^ 2 ≤ n ^ 3 := by
    have h := mul_nonneg (sq_nonneg n) (sub_nonneg.mpr hn)
    nlinarith
  have hsign : n ^ 3 * D * (N + 1) ≤ a * (a + 1) * n ^ 3 * L ^ 2 := by
    calc
      _ ≤ n ^ 3 * (a * L) * ((a + 1) * L) := by
        gcongr
      _ = _ := by ring
  have hsample : n ^ 2 * (D + 1) * (J + mU) ≤
      2 * a * (a + 1) * n ^ 3 * L ^ 2 := by
    calc
      _ ≤ n ^ 3 * ((a + 1) * L) * (2 * a * L) := by
        gcongr
      _ = _ := by ring
  dsimp [cappedNumericalWork]
  linarith

end SchurFormal
