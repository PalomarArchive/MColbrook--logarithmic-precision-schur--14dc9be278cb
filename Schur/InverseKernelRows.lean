module

public import Schur.InverseKernelScalar
public import Schur.HouseholderApply
public import Mathlib.Tactic

public section

namespace SchurFormal

@[expose] noncomputable def inverseAccAux (b : ℕ) (z : ℂ) : List (ℂ × ℂ) → ℂ
  | [] => z
  | p :: xs => roundComplex b (inverseAccAux b z xs - roundComplexMul b p.1 p.2)

@[expose] noncomputable def inverseAccumulate (b : ℕ) (z : ℂ) (xs : List (ℂ × ℂ)) : ℂ :=
  inverseAccAux b z xs.reverse

theorem inverseAccAux_error (b : ℕ) (hb : 2 ≤ b) (z : ℂ) (xs : List (ℂ × ℂ))
    (hsmall : (xs.length : ℝ) * roundingUnit b ≤ 1 / 4) :
    ‖inverseAccAux b z xs - (z - exactDot xs)‖ ≤
      16 * (xs.length : ℝ) * roundingUnit b * (‖z‖ + dotWeight xs) := by
  revert hsmall
  induction xs with
  | nil => simp [inverseAccAux, exactDot]
  | cons p xs ih =>
    intro hsmall
    let u := roundingUnit b
    let S := ‖z‖ + dotWeight xs
    let P := ‖p.1‖ * ‖p.2‖
    let A := inverseAccAux b z xs
    let D := roundComplexMul b p.1 p.2
    have hu : 0 ≤ u := (roundingUnit_pos b).le
    have hS : 0 ≤ S := add_nonneg (norm_nonneg z) (dotWeight_nonneg xs)
    have hP : 0 ≤ P := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hcons : ((xs.length : ℝ) + 1) * u ≤ 1 / 4 := by simpa using hsmall
    have htail : (xs.length : ℝ) * roundingUnit b ≤ 1 / 4 := by
      change (xs.length : ℝ) * u ≤ _
      nlinarith
    have heA : ‖A - (z - exactDot xs)‖ ≤ 16 * (xs.length : ℝ) * u * S := ih htail
    have hExact : ‖z - exactDot xs‖ ≤ S := (norm_sub_le z (exactDot xs)).trans
      (add_le_add le_rfl (exactDot_norm_le xs))
    have hAnorm : ‖A‖ ≤ 5 * S := by
      have ht := norm_add_le (A - (z - exactDot xs)) (z - exactDot xs)
      rw [sub_add_cancel] at ht
      have hw := mul_le_mul_of_nonneg_right htail hS
      change (xs.length : ℝ) * u * S ≤ _ at hw
      nlinarith
    have heD : ‖D - p.1 * p.2‖ ≤ 4 * u * P := by
      simpa only [P, u, mul_assoc] using roundComplexMul_error b hb p.1 p.2
    have hDnorm : ‖D‖ ≤ 2 * P := roundComplexMul_norm_le_two b hb p.1 p.2
    have heAdd : ‖roundComplex b (A - D) - (A - D)‖ ≤ u * (5 * S + 2 * P) := by
      have hn := (norm_sub_le A D).trans (add_le_add hAnorm hDnorm)
      exact (roundComplex_error b hb (A - D)).trans (mul_le_mul_of_nonneg_left hn hu)
    have hid : roundComplex b (A - D) - (z - (exactDot xs + p.1 * p.2)) =
        (roundComplex b (A - D) - (A - D)) +
          ((A - (z - exactDot xs)) - (D - p.1 * p.2)) := by ring
    have ht1 := norm_sub_le (A - (z - exactDot xs)) (D - p.1 * p.2)
    have ht2 := norm_add_le (roundComplex b (A - D) - (A - D))
      ((A - (z - exactDot xs)) - (D - p.1 * p.2))
    rw [← hid] at ht2
    have huS : 0 ≤ u * S := mul_nonneg hu hS
    have huP : 0 ≤ u * P := mul_nonneg hu hP
    have hkuP : 0 ≤ (xs.length : ℝ) * u * P := by positivity
    have he : ‖roundComplex b (A - D) - (z - (exactDot xs + p.1 * p.2))‖ ≤
        16 * ((xs.length : ℝ) + 1) * u * (S + P) := by
      nlinarith [ht1, ht2, heA, heD, heAdd, huS, huP, hkuP]
    simpa only [A, D, S, P, u, inverseAccAux, exactDot, dotWeight, List.length_cons,
      Nat.cast_add, Nat.cast_one, add_assoc] using he

theorem inverseAccumulate_error (b : ℕ) (hb : 2 ≤ b) (z : ℂ) (xs : List (ℂ × ℂ))
    (hsmall : (xs.length : ℝ) * roundingUnit b ≤ 1 / 4) :
    ‖inverseAccumulate b z xs - (z - exactDot xs)‖ ≤
      16 * (xs.length : ℝ) * roundingUnit b * (‖z‖ + dotWeight xs) := by
  simpa only [inverseAccumulate, List.length_reverse, qrExactDot_reverse,
    qrDotWeight_reverse] using inverseAccAux_error b hb z xs.reverse (by simpa using hsmall)

@[expose] noncomputable def inverseRowSolve (b : ℕ) (d rhs : ℂ) (xs : List (ℂ × ℂ)) : ℂ :=
  inverseComplexDiv b (inverseAccumulate b rhs xs) d

theorem inverseRowSolve_residual (b : ℕ) (hb : 2 ≤ b) (n : ℕ) (hn : 1 ≤ n)
    (d rhs : ℂ) (hd : d ≠ 0) (xs : List (ℂ × ℂ)) (hlen : xs.length ≤ n)
    (hsmall : (n : ℝ) * roundingUnit b ≤ 1 / 1024) :
    ‖d * inverseRowSolve b d rhs xs + exactDot xs - rhs‖ ≤
      64 * (n : ℝ) * roundingUnit b * (‖rhs‖ + dotWeight xs) := by
  let u := roundingUnit b
  let W := ‖rhs‖ + dotWeight xs
  let a := inverseAccumulate b rhs xs
  have hu : 0 ≤ u := (roundingUnit_pos b).le
  have hW : 0 ≤ W := add_nonneg (norm_nonneg rhs) (dotWeight_nonneg xs)
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlenreal : (xs.length : ℝ) ≤ n := by exact_mod_cast hlen
  have hmu : u ≤ (n : ℝ) * u := by nlinarith
  have husmall : roundingUnit b ≤ 1 / 64 := by
    change u ≤ _
    nlinarith [hsmall]
  have hlu : (xs.length : ℝ) * u ≤ (n : ℝ) * u :=
    mul_le_mul_of_nonneg_right hlenreal hu
  have htail : (xs.length : ℝ) * roundingUnit b ≤ 1 / 4 :=
    hlu.trans (hsmall.trans (by norm_num))
  have he : ‖a - (rhs - exactDot xs)‖ ≤ 16 * (xs.length : ℝ) * u * W :=
    inverseAccumulate_error b hb rhs xs htail
  have hExact : ‖rhs - exactDot xs‖ ≤ W := (norm_sub_le rhs (exactDot xs)).trans
    (add_le_add le_rfl (exactDot_norm_le xs))
  have hanorm : ‖a‖ ≤ 2 * W := by
    have ht := norm_add_le (a - (rhs - exactDot xs)) (rhs - exactDot xs)
    rw [sub_add_cancel] at ht
    have hw := mul_le_mul_of_nonneg_right (hlu.trans hsmall) hW
    nlinarith
  have hdiv : ‖d * inverseComplexDiv b a d - a‖ ≤ 32 * u * W := by
    have h := inverseComplexDiv_residual b hb a d hd husmall
    have hw := mul_le_mul_of_nonneg_left hanorm (by positivity : 0 ≤ 16 * u)
    nlinarith
  have hid : d * inverseRowSolve b d rhs xs + exactDot xs - rhs =
      (d * inverseComplexDiv b a d - a) + (a - (rhs - exactDot xs)) := by
    dsimp [inverseRowSolve, a]
    ring
  rw [hid]
  have ht := norm_add_le (d * inverseComplexDiv b a d - a) (a - (rhs - exactDot xs))
  have hlengthweighted := mul_le_mul_of_nonneg_right hlu hW
  have hunitweighted := mul_le_mul_of_nonneg_right hmu hW
  nlinarith [ht, hdiv, he, hlengthweighted, hunitweighted]

end SchurFormal
