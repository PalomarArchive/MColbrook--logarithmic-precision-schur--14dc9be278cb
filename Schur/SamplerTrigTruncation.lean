module

public import Schur.SamplerArctanTruncation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Tactic

/-! Uniform analytic Taylor tails for the sampler's actual |angle|≤7
domain and J≥32. The large finite base inequalities are kernel-checked
by norm_num. The remaining tail is a proved geometric comparison. -/

public section

namespace SchurFormal

@[expose] noncomputable def samplerTaylorMagnitude (x : ℝ) (offset j : ℕ) : ℝ :=
  |x| ^ (2 * j + offset) / (((2 * j + offset).factorial : ℕ) : ℝ)

@[expose] noncomputable def samplerTrigSeries (x : ℝ) (offset J : ℕ) : ℝ :=
  ∑ j ∈ Finset.range J, (-1) ^ j * x ^ (2 * j + offset) /
    (((2 * j + offset).factorial : ℕ) : ℝ)

theorem samplerTaylorMagnitude_nonneg (x : ℝ) (offset j : ℕ) :
    0 ≤ samplerTaylorMagnitude x offset j := by unfold samplerTaylorMagnitude; positivity

theorem samplerTaylorMagnitude_succ (x : ℝ) (offset j : ℕ) :
    samplerTaylorMagnitude x offset (j + 1) =
      samplerTaylorMagnitude x offset j * |x| ^ 2 /
        ((((2 * j + offset + 1 : ℕ) : ℝ)) * (((2 * j + offset + 2 : ℕ) : ℝ))) := by
  unfold samplerTaylorMagnitude
  rw [show 2 * (j + 1) + offset = (2 * j + offset) + 1 + 1 by omega]
  rw [Nat.factorial_succ, Nat.factorial_succ]
  rw [show 2 * j + offset + 1 + 1 = (2 * j + offset) + 2 by omega, pow_add]
  push_cast
  field_simp
  <;> ring

theorem samplerTaylorMagnitude_step (x : ℝ) (hx : |x| ≤ 7) (offset j : ℕ)
    (hj : 32 ≤ j) :
    samplerTaylorMagnitude x offset (j + 1) ≤
      (1 / 2 : ℝ) * samplerTaylorMagnitude x offset j := by
  rw [samplerTaylorMagnitude_succ]
  have h1 : (65 : ℝ) ≤ ((2 * j + offset + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 65 ≤ 2 * j + offset + 1)
  have h2 : (66 : ℝ) ≤ ((2 * j + offset + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 66 ≤ 2 * j + offset + 2)
  have hd : 0 < ((2 * j + offset + 1 : ℕ) : ℝ) * ((2 * j + offset + 2 : ℕ) : ℝ) := by positivity
  apply (div_le_iff₀ hd).mpr
  have hsq : |x| ^ 2 ≤ (49 : ℝ) := by nlinarith [abs_nonneg x]
  have hprod := mul_le_mul h1 h2 (by norm_num : (0 : ℝ) ≤ 66) (by positivity : (0 : ℝ) ≤ ((2 * j + offset + 1 : ℕ) : ℝ))
  have hcoef : |x| ^ 2 ≤ (1 / 2 : ℝ) *
      (((2 * j + offset + 1 : ℕ) : ℝ) * ((2 * j + offset + 2 : ℕ) : ℝ)) := by nlinarith
  have h := mul_le_mul_of_nonneg_left hcoef (samplerTaylorMagnitude_nonneg x offset j)
  nlinarith

theorem samplerTaylorMagnitude_geometric (x : ℝ) (hx : |x| ≤ 7) (offset J : ℕ)
    (hJ : 32 ≤ J) (k : ℕ) :
    samplerTaylorMagnitude x offset (J + k) ≤
      samplerTaylorMagnitude x offset J * (1 / 2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      _ ≤ (1 / 2 : ℝ) * samplerTaylorMagnitude x offset (J + k) :=
        samplerTaylorMagnitude_step x hx offset (J + k) (by omega)
      _ ≤ (1 / 2 : ℝ) * (samplerTaylorMagnitude x offset J * (1 / 2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by rw [pow_succ]; ring

theorem samplerTaylorMagnitude_base (x : ℝ) (hx : |x| ≤ 7) (offset : ℕ)
    (ho : offset ≤ 1) :
    samplerTaylorMagnitude x offset 32 ≤ (1 / 2 : ℝ) ^ 33 := by
  calc
    _ ≤ (7 : ℝ) ^ (2 * 32 + offset) / (((2 * 32 + offset).factorial : ℕ) : ℝ) := by
      unfold samplerTaylorMagnitude
      gcongr
    _ ≤ _ := by interval_cases offset <;> norm_num [Nat.factorial]

theorem samplerTaylorMagnitude_dyadic (x : ℝ) (hx : |x| ≤ 7) (offset : ℕ)
    (ho : offset ≤ 1) (J : ℕ) (hJ : 32 ≤ J) :
    samplerTaylorMagnitude x offset J ≤ (1 / 2 : ℝ) ^ (J + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hJ
  have h := samplerTaylorMagnitude_geometric x hx offset 32 (by omega) k
  have hw := mul_le_mul_of_nonneg_right (samplerTaylorMagnitude_base x hx offset ho)
    (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k)
  calc
    _ ≤ (1 / 2 : ℝ) ^ 33 * (1 / 2 : ℝ) ^ k := h.trans hw
    _ = _ := by rw [← pow_add]; congr 1 <;> omega

theorem samplerTrigSeries_error (x L : ℝ) (offset : ℕ) (ho : offset ≤ 1)
    (hx : |x| ≤ 7) (J : ℕ) (hJ : 32 ≤ J)
    (hf : HasSum (fun j : ℕ => (-1 : ℝ) ^ j * x ^ (2 * j + offset) /
      (((2 * j + offset).factorial : ℕ) : ℝ)) L) :
    |samplerTrigSeries x offset J - L| ≤ (2 : ℝ) ^ (-(J : ℤ)) := by
  have hterm : ∀ k, ‖(-1 : ℝ) ^ (k + J) * x ^ (2 * (k + J) + offset) /
      (((2 * (k + J) + offset).factorial : ℕ) : ℝ)‖ ≤
      samplerTaylorMagnitude x offset J * (1 / 2 : ℝ) ^ k := by
    intro k
    have he : ‖(-1 : ℝ) ^ (k + J) * x ^ (2 * (k + J) + offset) /
        (((2 * (k + J) + offset).factorial : ℕ) : ℝ)‖ =
        samplerTaylorMagnitude x offset (k + J) := by
      simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
        one_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity :
          (0 : ℝ) ≤ (((2 * (k + J) + offset).factorial : ℕ) : ℝ)), samplerTaylorMagnitude]
    rw [he, Nat.add_comm k J]
    exact samplerTaylorMagnitude_geometric x hx offset J hJ k
  have ht := samplerSeries_geometric_remainder _ L (samplerTaylorMagnitude x offset J)
    (1 / 2) hf (by norm_num) (by norm_num) J hterm
  norm_num at ht
  have hd := samplerTaylorMagnitude_dyadic x hx offset ho J hJ
  have hpow : 2 * (1 / 2 : ℝ) ^ (J + 1) = (2 : ℝ) ^ (-(J : ℤ)) := by
    rw [pow_succ, zpow_neg, zpow_natCast]
    rw [div_pow, one_pow]
    field_simp
  change |samplerTrigSeries x offset J - L| ≤ _
  have hout : |samplerTrigSeries x offset J - L| ≤ 2 * (1 / 2 : ℝ) ^ (J + 1) := by
    simp only [samplerTrigSeries, abs_sub_comm] at *
    nlinarith
  exact hout.trans_eq hpow

theorem samplerCosSeries_error (x : ℝ) (hx : |x| ≤ 7) (J : ℕ) (hJ : 32 ≤ J) :
    |samplerTrigSeries x 0 J - Real.cos x| ≤ (2 : ℝ) ^ (-(J : ℤ)) := by
  exact samplerTrigSeries_error x (Real.cos x) 0 (by omega) hx J hJ
    (by simpa only [Nat.add_zero] using Real.hasSum_cos x)

theorem samplerSinSeries_error (x : ℝ) (hx : |x| ≤ 7) (J : ℕ) (hJ : 32 ≤ J) :
    |samplerTrigSeries x 1 J - Real.sin x| ≤ (2 : ℝ) ^ (-(J : ℤ)) := by
  exact samplerTrigSeries_error x (Real.sin x) 1 (by omega) hx J hJ (Real.hasSum_sin x)

end SchurFormal
