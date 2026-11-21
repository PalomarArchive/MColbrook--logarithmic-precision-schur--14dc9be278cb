module

public import Schur.SamplerLogTruncation
public import Mathlib.Tactic

/-! Actual cached power/sum recurrences used by the reduced logarithm
and arctangent. The estimates here allow either sign at every addition.
They derive errors from the concrete scalar rounder. -/

public section

namespace SchurFormal

open Finset

@[expose] def samplerSigned (negative : Bool) (x : ℝ) : ℝ :=
  if negative then -x else x

@[expose] noncomputable def samplerOddStates (b : ℕ) (w ratio : ℝ)
    (negative : ℕ → Bool) : ℕ → ℝ × ℝ
  | 0 => (w, 0)
  | j + 1 =>
    let old := samplerOddStates b w ratio negative j
    (qrRoundReal b (old.1 * ratio),
      qrRoundReal b (old.2 + samplerSigned (negative j)
        (qrRoundReal b (old.1 / ((2 * j + 1 : ℕ) : ℝ)))))

@[expose] noncomputable def samplerOddExactSum (w : ℝ) (negative : ℕ → Bool) (J : ℕ) : ℝ :=
  ∑ j ∈ range J, samplerSigned (negative j) (w ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))

theorem samplerSigned_abs (negative : Bool) (x : ℝ) :
    |samplerSigned negative x| = |x| := by cases negative <;> simp [samplerSigned]

theorem samplerSigned_sub (negative : Bool) (x y : ℝ) :
    samplerSigned negative x - samplerSigned negative y = samplerSigned negative (x - y) := by
  cases negative <;> simp [samplerSigned] <;> ring

theorem samplerOddStates_power (b : ℕ) (hb : 2 ≤ b) (w ratio t : ℝ)
    (negative : ℕ → Bool) (hu : roundingUnit b ≤ 1 / 64)
    (hw : |w| ≤ 1 / 2) (hr : |ratio| ≤ 1 / 3) (ht : |t| ≤ 1 / 3)
    (hew : |w - t| ≤ 4 * roundingUnit b)
    (her : |ratio - t ^ 2| ≤ 5 * roundingUnit b) :
    ∀ j, |(samplerOddStates b w ratio negative j).1| ≤ 1 / 2 ∧
      |(samplerOddStates b w ratio negative j).1 - t ^ (2 * j + 1)| ≤ 16 * roundingUnit b := by
  let u := roundingUnit b
  have hu0 : 0 ≤ u := (roundingUnit_pos b).le
  intro j
  induction j with
  | zero =>
    simp only [samplerOddStates, Nat.mul_zero, Nat.zero_add, pow_one, Prod.fst]
    exact ⟨hw, by dsimp [u] at *; linarith⟩
  | succ j ih =>
    let p := (samplerOddStates b w ratio negative j).1
    let q := t ^ (2 * j + 1)
    have hp : |p| ≤ 1 / 2 := ih.1
    have he : |p - q| ≤ 16 * u := ih.2
    have hpr : |p * ratio| ≤ 1 / 6 := by
      rw [abs_mul]
      nlinarith [mul_le_mul hp hr (abs_nonneg ratio) (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hround : |qrRoundReal b (p * ratio) - p * ratio| ≤ u / 6 := by
      exact (qrRoundReal_error b hb _).trans
        (by have h := mul_le_mul_of_nonneg_left hpr hu0; dsimp [u] at *; nlinarith)
    have hpn : |qrRoundReal b (p * ratio)| ≤ 1 / 2 := by
      have htri := abs_add_le (qrRoundReal b (p * ratio) - p * ratio) (p * ratio)
      rw [sub_add_cancel] at htri
      dsimp [u] at *
      linarith
    have hq : |q| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg t) (by linarith)
    have hfirst : |(p - q) * ratio| ≤ (16 * u) * (1 / 3) := by
      rw [abs_mul]
      exact mul_le_mul he hr (abs_nonneg _) (by positivity)
    have hsecond : |q * (ratio - t ^ 2)| ≤ 5 * u := by
      rw [abs_mul]
      have h := mul_le_mul hq her (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      simpa only [one_mul] using h
    have hprod : |p * ratio - q * t ^ 2| ≤ (16 * u) * (1 / 3) + 5 * u := by
      have hid : p * ratio - q * t ^ 2 = (p - q) * ratio + q * (ratio - t ^ 2) := by ring
      rw [hid]
      exact (abs_add_le _ _).trans (add_le_add hfirst hsecond)
    have hnext : |qrRoundReal b (p * ratio) - q * t ^ 2| ≤ 16 * u := by
      have htri := abs_add_le (qrRoundReal b (p * ratio) - p * ratio) (p * ratio - q * t ^ 2)
      have hid : (qrRoundReal b (p * ratio) - p * ratio) + (p * ratio - q * t ^ 2) =
          qrRoundReal b (p * ratio) - q * t ^ 2 := by ring
      rw [hid] at htri
      linarith
    have hid : t ^ (2 * (j + 1) + 1) = q * t ^ 2 := by
      dsimp [q]
      rw [← pow_add]
      congr 1
    simpa only [samplerOddStates, Prod.fst, hid] using And.intro hpn hnext

theorem samplerOdd_divided_term (b : ℕ) (hb : 2 ≤ b) (p q d : ℝ)
    (hu : roundingUnit b ≤ 1 / 64) (hp : |p| ≤ 1 / 2)
    (hd : 1 ≤ d) (he : |p - q| ≤ 16 * roundingUnit b) :
    |qrRoundReal b (p / d)| ≤ 1 ∧
      |qrRoundReal b (p / d) - q / d| ≤ 17 * roundingUnit b := by
  have hu0 := (roundingUnit_pos b).le
  have hd0 : 0 < d := by linarith
  have hpd : |p / d| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hd0]
    apply (div_le_iff₀ hd0).mpr
    linarith
  have hR : |qrRoundReal b (p / d) - p / d| ≤ roundingUnit b / 2 := by
    exact (qrRoundReal_error b hb _).trans (by nlinarith [mul_le_mul_of_nonneg_left hpd hu0])
  have hD : |p / d - q / d| ≤ 16 * roundingUnit b := by
    rw [← sub_div, abs_div, abs_of_pos hd0]
    apply (div_le_iff₀ hd0).mpr
    nlinarith
  constructor
  · have ht := abs_add_le (qrRoundReal b (p / d) - p / d) (p / d)
    rw [sub_add_cancel] at ht
    linarith
  · have ht := abs_add_le (qrRoundReal b (p / d) - p / d) (p / d - q / d)
    have hid : (qrRoundReal b (p / d) - p / d) + (p / d - q / d) =
      qrRoundReal b (p / d) - q / d := by ring
    rw [hid] at ht
    linarith

theorem samplerOddExactSum_abs (t : ℝ) (negative : ℕ → Bool) (ht : |t| ≤ 1) (J : ℕ) :
    |samplerOddExactSum t negative J| ≤ (J : ℝ) := by
  unfold samplerOddExactSum
  calc
    _ ≤ ∑ j ∈ range J, |samplerSigned (negative j) (t ^ (2 * j + 1) / ((2 * j + 1 : ℕ) : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ range J, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [samplerSigned_abs, abs_div, abs_pow,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ))]
      have hd : (1 : ℝ) ≤ ((2 * j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * j + 1)
      apply (div_le_one (by positivity)).mpr
      exact (pow_le_one₀ (abs_nonneg t) ht).trans hd
    _ = _ := by simp

theorem samplerOddStates_sum_error (b : ℕ) (hb : 2 ≤ b) (w ratio t : ℝ)
    (negative : ℕ → Bool) (J : ℕ) (hu : roundingUnit b ≤ 1 / 64)
    (hsmall : (J : ℝ) * roundingUnit b ≤ 1 / 64)
    (hw : |w| ≤ 1 / 2) (hr : |ratio| ≤ 1 / 3) (ht : |t| ≤ 1 / 3)
    (hew : |w - t| ≤ 4 * roundingUnit b)
    (her : |ratio - t ^ 2| ≤ 5 * roundingUnit b) :
    |(samplerOddStates b w ratio negative J).2 - samplerOddExactSum t negative J| ≤
      32 * (J : ℝ) ^ 2 * roundingUnit b := by
  have hu0 := (roundingUnit_pos b).le
  have hpower := samplerOddStates_power b hb w ratio t negative hu hw hr ht hew her
  have hind : ∀ j, j ≤ J →
      |(samplerOddStates b w ratio negative j).2 - samplerOddExactSum t negative j| ≤
        32 * (j : ℝ) ^ 2 * roundingUnit b := by
    intro j
    induction j with
    | zero => simp [samplerOddStates, samplerOddExactSum]
    | succ j ih =>
      intro hj
      have heS := ih (by omega)
      let S := (samplerOddStates b w ratio negative j).2
      let T := samplerOddExactSum t negative j
      let p := (samplerOddStates b w ratio negative j).1
      let q := t ^ (2 * j + 1)
      let d : ℝ := ((2 * j + 1 : ℕ) : ℝ)
      let a := samplerSigned (negative j) (qrRoundReal b (p / d))
      let c := samplerSigned (negative j) (q / d)
      have hd : 1 ≤ d := by dsimp [d]; exact_mod_cast (by omega : 1 ≤ 2 * j + 1)
      obtain ⟨han, hae⟩ := samplerOdd_divided_term b hb p q d hu (hpower j).1 hd (hpower j).2
      have ha : |a| ≤ 1 := by simpa only [a, samplerSigned_abs] using han
      have heA : |a - c| ≤ 17 * roundingUnit b := by
        simpa only [a, c, samplerSigned_sub, samplerSigned_abs] using hae
      have hjs : (j : ℝ) * roundingUnit b ≤ 1 / 64 := by
        have hjr : (j : ℝ) ≤ J := by exact_mod_cast (by omega : j ≤ J)
        exact (mul_le_mul_of_nonneg_right hjr hu0).trans hsmall
      have hT : |T| ≤ (j : ℝ) := samplerOddExactSum_abs t negative (by linarith) j
      have hS : |S| ≤ 2 * (j : ℝ) := by
        have htS := abs_add_le (S - T) T
        rw [sub_add_cancel] at htS
        have hwS := mul_le_mul_of_nonneg_left hjs (by positivity : (0 : ℝ) ≤ 32 * j)
        change |S - T| ≤ _ at heS
        nlinarith
      have hround : |qrRoundReal b (S + a) - (S + a)| ≤
          roundingUnit b * (2 * (j : ℝ) + 1) := by
        exact (qrRoundReal_error b hb _).trans (mul_le_mul_of_nonneg_left
          ((abs_add_le S a).trans (add_le_add hS ha)) hu0)
      have htri1 := abs_add_le (S - T) (a - c)
      have htri2 := abs_add_le (qrRoundReal b (S + a) - (S + a)) ((S - T) + (a - c))
      have hid : (qrRoundReal b (S + a) - (S + a)) + ((S - T) + (a - c)) =
          qrRoundReal b (S + a) - (T + c) := by ring
      rw [hid] at htri2
      have hout : |qrRoundReal b (S + a) - (T + c)| ≤
          32 * ((j : ℝ) + 1) ^ 2 * roundingUnit b := by
        change |S - T| ≤ _ at heS
        nlinarith
      simpa only [samplerOddStates, samplerOddExactSum, Finset.sum_range_succ,
        Nat.cast_add, Nat.cast_one, S, T, p, q, d, a, c] using hout
  exact hind J le_rfl

end SchurFormal
