module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Arithmetic and finite-union pieces of the Schur confidence budget

These are component lemmas. They do not assert the Gaussian tail bounds,
sampler coupling, correctness of spectral subdivision, or the main theorem.
All proofs are ordinary kernel-checkable Lean proofs.
-/

public section

namespace SchurFormal

/-- The conditioning term is controlled by the square-root choice for `t`. -/
theorem conditionBudget_le
    (n γ β t : ℝ) (hγ : 0 < γ) (hβ : 0 < β) (ht : 0 < t)
    (hchoice : Real.sqrt (9 * n ^ 3 / (γ ^ 2 * β)) ≤ t) :
    9 * n ^ 3 / (γ ^ 2 * t ^ 2) ≤ β := by
  have hsquare : 9 * n ^ 3 / (γ ^ 2 * β) ≤ t ^ 2 :=
    (Real.sqrt_le_iff.mp hchoice).2
  have hden : 0 < γ ^ 2 * β := by positivity
  have hmul := (div_le_iff₀ hden).mp hsquare
  apply (div_le_iff₀ (by positivity : 0 < γ ^ 2 * t ^ 2)).2
  nlinarith [hmul]

/-- The sixth-power sufficient choice for `r` controls the gap term. -/
theorem gapBudget_le
    (n γ β t r : ℝ) (hn : 0 < n) (hγ : 0 < γ) (ht : 0 < t)
    (hchoice : r ^ 6 ≤ β * γ ^ 8 / (576 * t ^ 8 * n ^ 8)) :
    576 * t ^ 8 * r ^ 6 * n ^ 8 / γ ^ 8 ≤ β := by
  have hden : 0 < 576 * t ^ 8 * n ^ 8 := by positivity
  have hmul := (le_div_iff₀ hden).mp hchoice
  apply (div_le_iff₀ (by positivity : 0 < γ ^ 8)).2
  nlinarith [hmul]

/-- The endpoint budget actually uses only three quarters of `β`. -/
theorem samplerBudget_le_three_quarters
    (n β a : ℝ) (hn : 0 < n)
    (hchoice : a ≤ β / (8 * n ^ 3)) :
    6 * n ^ 3 * a ≤ 3 * β / 4 := by
  have hden : 0 < 8 * n ^ 3 := by positivity
  have hmul := (le_div_iff₀ hden).mp hchoice
  nlinarith [hmul]

theorem samplerBudget_lt
    (n β a : ℝ) (hn : 0 < n) (hβ : 0 < β)
    (hchoice : a ≤ β / (8 * n ^ 3)) :
    6 * n ^ 3 * a < β := by
  have h := samplerBudget_le_three_quarters n β a hn hchoice
  linarith

/-- Substituting the selected grid margin spends exactly half the grid budget. -/
theorem gridMarginBudget_eq
    (n h β : ℝ) (hn : 0 < n) (hh : 0 < h) :
    4 * n * (h * β / (8 * n)) / h = β / 2 := by
  field_simp [ne_of_gt hn, ne_of_gt hh]
  <;> ring

/-- Rounding the grid mesh upward can only decrease its probability term. -/
theorem gridMeshBudget_le_half
    (n M β : ℝ) (hM : 0 < M) (hβ : 0 < β)
    (hchoice : 8 * n / β ≤ M) :
    4 * n / M ≤ β / 2 := by
  have hmul := (div_le_iff₀ hβ).mp hchoice
  apply (div_le_iff₀ hM).2
  nlinarith [hmul]

theorem gridBudget_le
    (n h η M β : ℝ) (hn : 0 < n) (hh : 0 < h)
    (hM : 0 < M) (hβ : 0 < β)
    (hη : η = h * β / (8 * n)) (hchoice : 8 * n / β ≤ M) :
    4 * n * η / h + 4 * n / M ≤ β := by
  rw [hη, gridMarginBudget_eq n h β hn hh]
  have hmesh := gridMeshBudget_le_half n M β hM hβ hchoice
  linarith

/-- The square-root sufficient range threshold controls all range failures. -/
theorem rangeBudget_le
    (n β s : ℝ) (hn : 0 < n) (hchoice : s ^ 2 ≤ β / n ^ 3) :
    n ^ 3 * s ^ 2 ≤ β := by
  have hmul := (le_div_iff₀ (by positivity : 0 < n ^ 3)).mp hchoice
  nlinarith [hmul]

/-- The deterministic expression in the joint failure bound when `ω=0`. -/
@[expose] noncomputable def totalFailureBound (n γ t r a η h M s : ℝ) : ℝ :=
  9 * n ^ 3 / (γ ^ 2 * t ^ 2) +
    576 * t ^ 8 * r ^ 6 * n ^ 8 / γ ^ 8 +
    6 * n ^ 3 * a + (4 * n * η / h + 4 * n / M) + n ^ 3 * s ^ 2

/-- Combining the five independently supplied arithmetic budget inequalities. -/
theorem fiveBudget_le
    (β c g a grid range : ℝ)
    (hc : c ≤ β) (hg : g ≤ β) (ha : a ≤ β)
    (hgrid : grid ≤ β) (hrange : range ≤ β) :
    c + g + a + grid + range ≤ 5 * β := by
  linarith

/-- Positive requests leave strict slack after five allocations of `p/8`. -/
theorem fiveEighths_lt (p : ℝ) (hp : 0 < p) : 5 * p / 8 < p := by
  linarith

/-- The explicit sufficient algebraic choices imply both advertised total bounds.

The root/mesh hypotheses are the obligations to be discharged by a formal
parameter selector. This theorem does not assume the resulting total bound.
-/
theorem explicitTotalFailureBound
    (n γ t r a η h M s p : ℝ)
    (hn : 0 < n) (hγ : 0 < γ) (ht : 0 < t)
    (hh : 0 < h) (hM : 0 < M) (hp : 0 < p)
    (htChoice : Real.sqrt (9 * n ^ 3 / (γ ^ 2 * (p / 8))) ≤ t)
    (hrChoice : r ^ 6 ≤ (p / 8) * γ ^ 8 / (576 * t ^ 8 * n ^ 8))
    (haChoice : a ≤ (p / 8) / (8 * n ^ 3))
    (hηChoice : η = h * (p / 8) / (8 * n))
    (hMChoice : 8 * n / (p / 8) ≤ M)
    (hsChoice : s ^ 2 ≤ (p / 8) / n ^ 3) :
    totalFailureBound n γ t r a η h M s ≤ 5 * p / 8 ∧
      totalFailureBound n γ t r a η h M s < p := by
  have hβ : 0 < p / 8 := by positivity
  have hc := conditionBudget_le n γ (p / 8) t hγ hβ ht htChoice
  have hg := gapBudget_le n γ (p / 8) t r hn hγ ht hrChoice
  have ha := (samplerBudget_lt n (p / 8) a hn hβ haChoice).le
  have hgrid := gridBudget_le n h η M (p / 8) hn hh hM hβ hηChoice hMChoice
  have hrange := rangeBudget_le n (p / 8) s hn hsChoice
  have hsum := fiveBudget_le (p / 8) _ _ _ _ _ hc hg ha hgrid hrange
  have htotal : totalFailureBound n γ t r a η h M s ≤ 5 * p / 8 := by
    dsimp [totalFailureBound]
    linarith
  exact ⟨htotal, lt_of_le_of_lt htotal (fiveEighths_lt p hp)⟩

open MeasureTheory

/-- Five-event union bound. No independence or event-measurability is assumed. -/
theorem measure_five_union_le
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B C D E : Set Ω) :
    μ ((((A ∪ B) ∪ C) ∪ D) ∪ E) ≤ μ A + μ B + μ C + μ D + μ E := by
  have hAB : μ (A ∪ B) ≤ μ A + μ B := measure_union_le A B
  have hABC : μ ((A ∪ B) ∪ C) ≤ μ A + μ B + μ C :=
    (measure_union_le (A ∪ B) C).trans (add_le_add hAB le_rfl)
  have hABCD : μ (((A ∪ B) ∪ C) ∪ D) ≤ μ A + μ B + μ C + μ D :=
    (measure_union_le ((A ∪ B) ∪ C) D).trans (add_le_add hABC le_rfl)
  exact (measure_union_le (((A ∪ B) ∪ C) ∪ D) E).trans
    (add_le_add hABCD le_rfl)

/-- An actual measure-theoretic confidence bridge from five component event bounds.

It does not supply those component bounds for the Schur algorithm; those
remain separate analytic/probabilistic obligations.
-/
theorem measure_five_budget_lt_request
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B C D E : Set Ω) (p : ℝ) (hp : 0 < p)
    (hA : μ A ≤ ENNReal.ofReal (p / 8))
    (hB : μ B ≤ ENNReal.ofReal (p / 8))
    (hC : μ C ≤ ENNReal.ofReal (p / 8))
    (hD : μ D ≤ ENNReal.ofReal (p / 8))
    (hE : μ E ≤ ENNReal.ofReal (p / 8)) :
    μ ((((A ∪ B) ∪ C) ∪ D) ∪ E) < ENNReal.ofReal p := by
  have hβ : 0 ≤ p / 8 := by positivity
  have hsum :
      ENNReal.ofReal (p / 8) + ENNReal.ofReal (p / 8) +
          ENNReal.ofReal (p / 8) + ENNReal.ofReal (p / 8) +
          ENNReal.ofReal (p / 8) = ENNReal.ofReal (5 * p / 8) := by
    rw [← ENNReal.ofReal_add hβ hβ,
      ← ENNReal.ofReal_add (show 0 ≤ p / 8 + p / 8 by positivity) hβ,
      ← ENNReal.ofReal_add (show 0 ≤ p / 8 + p / 8 + p / 8 by positivity) hβ,
      ← ENNReal.ofReal_add (show 0 ≤ p / 8 + p / 8 + p / 8 + p / 8 by positivity) hβ]
    congr 1
    ring
  have hbound : μ ((((A ∪ B) ∪ C) ∪ D) ∪ E) ≤ ENNReal.ofReal (5 * p / 8) := by
    calc
      _ ≤ μ A + μ B + μ C + μ D + μ E := measure_five_union_le μ A B C D E
      _ ≤ ENNReal.ofReal (p / 8) + ENNReal.ofReal (p / 8) +
            ENNReal.ofReal (p / 8) + ENNReal.ofReal (p / 8) +
            ENNReal.ofReal (p / 8) :=
        add_le_add (add_le_add (add_le_add (add_le_add hA hB) hC) hD) hE
      _ = ENNReal.ofReal (5 * p / 8) := hsum
  exact lt_of_le_of_lt hbound
    ((ENNReal.ofReal_lt_ofReal_iff hp).2 (fiveEighths_lt p hp))

end SchurFormal
