module

public import Schur.HouseholderNorm
public import Mathlib.Tactic

/-! Relative error propagation through the sampler's actual two-round
multiply/divide update. Exact coefficient loading is separate. No zero
exclusion is needed for the exact term, so zero-angle branches are covered. -/

public section

namespace SchurFormal

@[expose] noncomputable def samplerRoundedMulDiv (b : ℕ) (a r d : ℝ) : ℝ :=
  qrRoundReal b (qrRoundReal b (a * r) / d)

theorem samplerRelative_abs (a A ε : ℝ) (hε : 0 ≤ ε)
    (he : |A - a| ≤ ε * |a|) : |A| ≤ (1 + ε) * |a| := by
  have h := abs_add_le (A - a) a
  rw [sub_add_cancel] at h
  linarith

theorem samplerRelative_round (b : ℕ) (hb : 2 ≤ b) (a A ε : ℝ)
    (hε : 0 ≤ ε) (he : |A - a| ≤ ε * |a|) :
    |qrRoundReal b A - a| ≤ ((1 + roundingUnit b) * (1 + ε) - 1) * |a| := by
  have hn := samplerRelative_abs a A ε hε he
  have hr := (qrRoundReal_error b hb A).trans
    (mul_le_mul_of_nonneg_left hn (roundingUnit_pos b).le)
  calc
    _ ≤ |qrRoundReal b A - A| + |A - a| := abs_sub_le _ _ _
    _ ≤ roundingUnit b * ((1 + ε) * |a|) + ε * |a| := add_le_add hr he
    _ = _ := by ring

theorem samplerRelative_mul (a A ε r R δ : ℝ) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (he : |A - a| ≤ ε * |a|) (hf : |R - r| ≤ δ * |r|) :
    |A * R - a * r| ≤ ((1 + ε) * (1 + δ) - 1) * |a * r| := by
  have hR := samplerRelative_abs r R δ hδ hf
  have h1 : |(A - a) * R| ≤ (ε * |a|) * ((1 + δ) * |r|) := by
    rw [abs_mul]
    exact mul_le_mul he hR (abs_nonneg _) (by positivity)
  have h2 : |a * (R - r)| ≤ |a| * (δ * |r|) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hf (abs_nonneg a)
  have hid : A * R - a * r = (A - a) * R + a * (R - r) := by ring
  rw [hid]
  calc
    _ ≤ |(A - a) * R| + |a * (R - r)| := abs_add_le _ _
    _ ≤ (ε * |a|) * ((1 + δ) * |r|) + |a| * (δ * |r|) := add_le_add h1 h2
    _ = _ := by rw [abs_mul]; ring

theorem samplerRelative_div (a A ε d : ℝ) (hε : 0 ≤ ε) (hd : 0 < d)
    (he : |A - a| ≤ ε * |a|) :
    |A / d - a / d| ≤ ε * |a / d| := by
  rw [← sub_div, abs_div, abs_of_pos hd, abs_div, abs_of_pos hd]
  calc
    _ ≤ (ε * |a|) / d := by gcongr
    _ = _ := by ring

theorem samplerRelative_mulDiv (b : ℕ) (hb : 2 ≤ b) (a A ε r R δ d : ℝ)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hd : 0 < d)
    (he : |A - a| ≤ ε * |a|) (hf : |R - r| ≤ δ * |r|) :
    |samplerRoundedMulDiv b A R d - a * r / d| ≤
      ((1 + ε) * (1 + δ) * (1 + roundingUnit b) ^ 2 - 1) * |a * r / d| := by
  let γ := (1 + ε) * (1 + δ) - 1
  have hγ : 0 ≤ γ := by dsimp [γ]; nlinarith
  have hp := samplerRelative_mul a A ε r R δ hε hδ he hf
  have hr := samplerRelative_round b hb (a * r) (A * R) γ hγ hp
  let η := (1 + roundingUnit b) * (1 + γ) - 1
  have hη : 0 ≤ η := by
    dsimp [η]
    nlinarith [(roundingUnit_pos b).le]
  have hdv := samplerRelative_div (a * r) (qrRoundReal b (A * R)) η d hη hd hr
  have hout := samplerRelative_round b hb (a * r / d) (qrRoundReal b (A * R) / d) η hη hdv
  have hid : (1 + roundingUnit b) * (1 + η) - 1 =
      (1 + ε) * (1 + δ) * (1 + roundingUnit b) ^ 2 - 1 := by dsimp [η, γ]; ring
  rw [hid] at hout
  exact hout

end SchurFormal
