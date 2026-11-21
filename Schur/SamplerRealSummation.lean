module

public import Schur.HouseholderNorm
public import Mathlib.Tactic

/-! The actual left-to-right rounded real summation kernel. The internal
recursion visits its tail first and the public routine reverses the list. -/

public section

namespace SchurFormal

@[expose] noncomputable def samplerRealSumAux (b : ℕ) : List ℝ → ℝ
  | [] => 0
  | x :: xs => qrRoundReal b (samplerRealSumAux b xs + x)

@[expose] noncomputable def samplerRoundedRealSum (b : ℕ) (xs : List ℝ) : ℝ :=
  samplerRealSumAux b xs.reverse

theorem samplerAbs_listSum (xs : List ℝ) : |xs.sum| ≤ (xs.map abs).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simpa only [List.sum_cons, List.map_cons] using
      (abs_add_le x xs.sum).trans (add_le_add (le_refl |x|) ih)

theorem samplerRealSumAux_error (b : ℕ) (hb : 2 ≤ b) (xs : List ℝ)
    (hsmall : (xs.length : ℝ) * roundingUnit b ≤ 1 / 4) :
    |samplerRealSumAux b xs - xs.sum| ≤
      4 * (xs.length : ℝ) * roundingUnit b * (xs.map abs).sum := by
  revert hsmall
  induction xs with
  | nil => simp [samplerRealSumAux]
  | cons x xs ih =>
    intro hsmall
    let u := roundingUnit b
    let S := (xs.map abs).sum
    let P := |x|
    let A := samplerRealSumAux b xs
    have hu : 0 ≤ u := (roundingUnit_pos b).le
    have hS : 0 ≤ S := by
      apply List.sum_nonneg
      intro y hy
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
      exact abs_nonneg z
    have hP : 0 ≤ P := abs_nonneg _
    have hcons : ((xs.length : ℝ) + 1) * u ≤ 1 / 4 := by simpa only [List.length_cons, Nat.cast_add, Nat.cast_one] using hsmall
    have htail : (xs.length : ℝ) * roundingUnit b ≤ 1 / 4 := by change (xs.length : ℝ) * u ≤ _; nlinarith
    have he : |A - xs.sum| ≤ 4 * (xs.length : ℝ) * u * S := ih htail
    have hAn : |A| ≤ 2 * S := by
      have h := abs_add_le (A - xs.sum) xs.sum
      rw [sub_add_cancel] at h
      have hs := samplerAbs_listSum xs
      have hw := mul_le_mul_of_nonneg_right htail hS
      change (xs.length : ℝ) * u * S ≤ _ at hw
      nlinarith
    have hround : |qrRoundReal b (A + x) - (A + x)| ≤ u * (2 * S + P) := by
      exact (qrRoundReal_error b hb _).trans
        (mul_le_mul_of_nonneg_left ((abs_add_le A x).trans (by dsimp [P]; linarith)) hu)
    have ht := abs_add_le (qrRoundReal b (A + x) - (A + x)) (A - xs.sum)
    have hid : (qrRoundReal b (A + x) - (A + x)) + (A - xs.sum) =
        qrRoundReal b (A + x) - (x + xs.sum) := by ring
    rw [hid] at ht
    have hkuP : 0 ≤ (xs.length : ℝ) * u * P := by positivity
    have hfinal : |qrRoundReal b (A + x) - (x + xs.sum)| ≤
        4 * ((xs.length : ℝ) + 1) * u * (P + S) := by nlinarith
    simpa only [samplerRealSumAux, List.length_cons, List.sum_cons,
      List.map_cons, Nat.cast_add, Nat.cast_one, A, u, P, S] using hfinal

theorem samplerRoundedRealSum_error (b : ℕ) (hb : 2 ≤ b) (xs : List ℝ)
    (hsmall : (xs.length : ℝ) * roundingUnit b ≤ 1 / 4) :
    |samplerRoundedRealSum b xs - xs.sum| ≤
      4 * (xs.length : ℝ) * roundingUnit b * (xs.map abs).sum := by
  simpa only [samplerRoundedRealSum, List.length_reverse, List.sum_reverse,
    List.map_reverse] using samplerRealSumAux_error b hb xs.reverse (by simpa using hsmall)

theorem samplerRoundedRealSum_append_one (b : ℕ) (xs : List ℝ) (x : ℝ) :
    samplerRoundedRealSum b (xs ++ [x]) = qrRoundReal b (samplerRoundedRealSum b xs + x) := by
  simp [samplerRoundedRealSum, List.reverse_append, samplerRealSumAux]

theorem samplerRoundedRealSum_ofFn_error (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (f : Fin J → ℝ)
    (hsmall : (J : ℝ) * roundingUnit b ≤ 1 / 4) :
    |samplerRoundedRealSum b (List.ofFn f) - ∑ j, f j| ≤
      4 * (J : ℝ) * roundingUnit b * ∑ j, |f j| := by
  simpa only [List.length_ofFn, List.sum_ofFn, List.map_ofFn, Function.comp_apply] using
    samplerRoundedRealSum_error b hb (List.ofFn f) (by simpa using hsmall)

end SchurFormal
