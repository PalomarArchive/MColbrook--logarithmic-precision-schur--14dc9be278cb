module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Real request rounding to dyadic values

This proves the existence/specification bridge for arbitrary positive real
requests. It is not a refinement proof for the Python integer selector.
-/

public section

namespace SchurFormal

/-- Every positive real request has a dyadic value in the required half-open interval. -/
theorem exists_dyadicRequest (p : ℝ) (hp : 0 < p) :
    ∃ e : ℤ, p / 2 < (2 : ℝ) ^ e ∧ (2 : ℝ) ^ e ≤ p := by
  obtain ⟨e, he⟩ := exists_mem_Ico_zpow hp (by norm_num : (1 : ℝ) < 2)
  have hstep : (2 : ℝ) ^ (e + 1) = (2 : ℝ) ^ e * 2 := by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
  have hupper : p < (2 : ℝ) ^ e * 2 := by
    rw [← hstep]
    exact he.2
  exact ⟨e, by linarith, he.1⟩

/-- A mathematical selector. Its proof uses the Archimedean property, not an oracle assumption. -/
@[expose] noncomputable def dyadicRequest (p : ℝ) : ℝ :=
  if hp : 0 < p then (2 : ℝ) ^ Classical.choose (exists_dyadicRequest p hp) else 0

theorem dyadicRequest_spec (p : ℝ) (hp : 0 < p) :
    p / 2 < dyadicRequest p ∧ dyadicRequest p ≤ p := by
  simpa only [dyadicRequest, dif_pos hp] using
    (Classical.choose_spec (exists_dyadicRequest p hp))

theorem dyadicRequest_is_power (p : ℝ) (hp : 0 < p) :
    ∃ e : ℤ, dyadicRequest p = (2 : ℝ) ^ e := by
  refine ⟨Classical.choose (exists_dyadicRequest p hp), ?_⟩
  simp only [dyadicRequest, dif_pos hp]

theorem dyadicRequest_pos (p : ℝ) (hp : 0 < p) : 0 < dyadicRequest p := by
  have h := (dyadicRequest_spec p hp).1
  linarith

/-- Both requests may be rounded as required before entering the remaining construction. -/
theorem exists_dyadicRequests (δ p : ℝ) (hδ : 0 < δ) (hp : 0 < p) :
    ∃ eδ ep : ℤ,
      (δ / 2 < (2 : ℝ) ^ eδ ∧ (2 : ℝ) ^ eδ ≤ δ) ∧
      (p / 2 < (2 : ℝ) ^ ep ∧ (2 : ℝ) ^ ep ≤ p) := by
  obtain ⟨eδ, hδe⟩ := exists_dyadicRequest δ hδ
  obtain ⟨ep, hpe⟩ := exists_dyadicRequest p hp
  exact ⟨eδ, ep, hδe, hpe⟩

/-- Rounding two requests changes their product by less than a factor four. -/
theorem dyadicRequest_product_bounds
    (δ p : ℝ) (hδ : 0 < δ) (hp : 0 < p) :
    δ * p / 4 < dyadicRequest δ * dyadicRequest p ∧
      dyadicRequest δ * dyadicRequest p ≤ δ * p := by
  have hδspec := dyadicRequest_spec δ hδ
  have hpspec := dyadicRequest_spec p hp
  have hδpos := dyadicRequest_pos δ hδ
  have hppos := dyadicRequest_pos p hp
  constructor
  · calc
      δ * p / 4 = (δ / 2) * (p / 2) := by ring
      _ < dyadicRequest δ * (p / 2) :=
        mul_lt_mul_of_pos_right hδspec.1 (by positivity)
      _ < dyadicRequest δ * dyadicRequest p :=
        mul_lt_mul_of_pos_left hpspec.1 hδpos
  · calc
      dyadicRequest δ * dyadicRequest p ≤ δ * dyadicRequest p :=
        mul_le_mul_of_nonneg_right hδspec.2 hppos.le
      _ ≤ δ * p := mul_le_mul_of_nonneg_left hpspec.2 hδ.le

/-- The ratio underlying the logarithmic scale changes by a factor less than four. -/
theorem dyadicRequest_scale_bounds
    (n δ p : ℝ) (hn : 0 < n) (hδ : 0 < δ) (hp : 0 < p) :
    n / (δ * p) ≤ n / (dyadicRequest δ * dyadicRequest p) ∧
      n / (dyadicRequest δ * dyadicRequest p) < 4 * n / (δ * p) := by
  have hprod := dyadicRequest_product_bounds δ p hδ hp
  have hden : 0 < δ * p := mul_pos hδ hp
  have hrden : 0 < dyadicRequest δ * dyadicRequest p :=
    mul_pos (dyadicRequest_pos δ hδ) (dyadicRequest_pos p hp)
  constructor
  · apply (div_le_div_iff₀ hden hrden).2
    exact mul_le_mul_of_nonneg_left hprod.2 hn.le
  · apply (div_lt_div_iff₀ hrden hden).2
    have hscaled := mul_lt_mul_of_pos_left hprod.1 (by positivity : 0 < 4 * n)
    nlinarith [hscaled]

end SchurFormal
