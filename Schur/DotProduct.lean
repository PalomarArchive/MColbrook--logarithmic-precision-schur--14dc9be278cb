module

public import Schur.ComplexRounding
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! A concrete complex dot kernel. The recursion evaluates the tail before
adding the head product. Each complex product uses the rounded real operations
in ComplexRounding, and each additional complex addition rounds both components. -/

public section

open scoped BigOperators

namespace SchurFormal

@[expose] noncomputable def exactDot : List (ℂ × ℂ) → ℂ
  | [] => 0
  | p :: xs => exactDot xs + p.1 * p.2

@[expose] noncomputable def roundedDot (b : ℕ) : List (ℂ × ℂ) → ℂ
  | [] => 0
  | p :: xs => roundComplexAdd b (roundedDot b xs) (roundComplexMul b p.1 p.2)

@[expose] noncomputable def dotWeight : List (ℂ × ℂ) → ℝ
  | [] => 0
  | p :: xs => dotWeight xs + ‖p.1‖ * ‖p.2‖

theorem dotWeight_nonneg (xs : List (ℂ × ℂ)) : 0 ≤ dotWeight xs := by
  induction xs with
  | nil => simp [dotWeight]
  | cons p xs ih =>
    simp only [dotWeight]
    exact add_nonneg ih (mul_nonneg (norm_nonneg _) (norm_nonneg _))

theorem exactDot_norm_le (xs : List (ℂ × ℂ)) : ‖exactDot xs‖ ≤ dotWeight xs := by
  induction xs with
  | nil => simp [exactDot, dotWeight]
  | cons p xs ih =>
    have h := norm_add_le (exactDot xs) (p.1 * p.2)
    simp only [norm_mul] at h
    simpa only [exactDot, dotWeight] using h.trans (add_le_add ih le_rfl)

theorem exactDot_eq_sum (xs : List (ℂ × ℂ)) :
    exactDot xs = (xs.map (fun p => p.1 * p.2)).sum := by
  induction xs with
  | nil => simp [exactDot]
  | cons p xs ih =>
    simp only [exactDot, List.map_cons, List.sum_cons, ih]
    exact add_comm _ _

theorem dotWeight_eq_sum (xs : List (ℂ × ℂ)) :
    dotWeight xs = (xs.map (fun p => ‖p.1‖ * ‖p.2‖)).sum := by
  induction xs with
  | nil => simp [dotWeight]
  | cons p xs ih =>
    simp only [dotWeight, List.map_cons, List.sum_cons, ih]
    exact add_comm _ _

theorem roundComplexMul_norm_le_two (b : ℕ) (hb : 2 ≤ b) (z w : ℂ) :
    ‖roundComplexMul b z w‖ ≤ 2 * (‖z‖ * ‖w‖) := by
  have herr := roundComplexMul_error b hb z w
  have htri := norm_add_le (roundComplexMul b z w - z * w) (z * w)
  simp only [sub_add_cancel, norm_mul] at htri
  have hquarter := roundingUnit_le_quarter b hb
  have hweighted := mul_le_mul_of_nonneg_right hquarter
    (mul_nonneg (norm_nonneg z) (norm_nonneg w))
  nlinarith [herr, htri, hweighted]

/-- The error bound is derived from the concrete rounded operations. -/
theorem roundedDot_error (b : ℕ) (hb : 2 ≤ b) (xs : List (ℂ × ℂ))
    (hsmall : (xs.length : ℝ) * roundingUnit b ≤ 1 / 4) :
    ‖roundedDot b xs - exactDot xs‖ ≤
      16 * (xs.length : ℝ) * roundingUnit b * dotWeight xs := by
  revert hsmall
  induction xs with
  | nil =>
    intro hsmall
    simp [roundedDot, exactDot, dotWeight]
  | cons p xs ih =>
    intro hsmall
    have hu : 0 ≤ roundingUnit b := (roundingUnit_pos b).le
    have hS : 0 ≤ dotWeight xs := dotWeight_nonneg xs
    have hP : 0 ≤ ‖p.1‖ * ‖p.2‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hconsSmall : ((xs.length : ℝ) + 1) * roundingUnit b ≤ 1 / 4 := by
      simpa only [List.length_cons, Nat.cast_add, Nat.cast_one] using hsmall
    have htailSmall : (xs.length : ℝ) * roundingUnit b ≤ 1 / 4 := by
      nlinarith [hconsSmall, hu]
    have htailError := ih htailSmall
    have htailExact := exactDot_norm_le xs
    have htailTriangle := norm_add_le (roundedDot b xs - exactDot xs) (exactDot xs)
    simp only [sub_add_cancel] at htailTriangle
    have htailWeighted := mul_le_mul_of_nonneg_right htailSmall hS
    have htailNorm : ‖roundedDot b xs‖ ≤ 5 * dotWeight xs := by
      nlinarith [htailTriangle, htailError, htailExact, htailWeighted]
    have hproductNorm := roundComplexMul_norm_le_two b hb p.1 p.2
    have hproductError :
        ‖roundComplexMul b p.1 p.2 - p.1 * p.2‖ ≤
          4 * roundingUnit b * (‖p.1‖ * ‖p.2‖) := by
      simpa only [mul_assoc] using roundComplexMul_error b hb p.1 p.2
    have haddError :=
      roundComplexAdd_error b hb (roundedDot b xs) (roundComplexMul b p.1 p.2)
    have haddWeighted :
        ‖roundComplexAdd b (roundedDot b xs) (roundComplexMul b p.1 p.2) -
            (roundedDot b xs + roundComplexMul b p.1 p.2)‖ ≤
          roundingUnit b * (5 * dotWeight xs + 2 * (‖p.1‖ * ‖p.2‖)) :=
      haddError.trans (mul_le_mul_of_nonneg_left
        (add_le_add htailNorm hproductNorm) hu)
    have hsplit :
        roundComplexAdd b (roundedDot b xs) (roundComplexMul b p.1 p.2) -
            (exactDot xs + p.1 * p.2) =
          (roundComplexAdd b (roundedDot b xs) (roundComplexMul b p.1 p.2) -
              (roundedDot b xs + roundComplexMul b p.1 p.2)) +
            ((roundedDot b xs - exactDot xs) +
              (roundComplexMul b p.1 p.2 - p.1 * p.2)) := by ring
    have htri := norm_add_le
      (roundComplexAdd b (roundedDot b xs) (roundComplexMul b p.1 p.2) -
        (roundedDot b xs + roundComplexMul b p.1 p.2))
      ((roundedDot b xs - exactDot xs) + (roundComplexMul b p.1 p.2 - p.1 * p.2))
    rw [← hsplit] at htri
    have htriTail := norm_add_le
      (roundedDot b xs - exactDot xs) (roundComplexMul b p.1 p.2 - p.1 * p.2)
    have hlocalTotal :
        ‖roundComplexAdd b (roundedDot b xs) (roundComplexMul b p.1 p.2) -
            (exactDot xs + p.1 * p.2)‖ ≤
          roundingUnit b * (5 * dotWeight xs + 2 * (‖p.1‖ * ‖p.2‖)) +
            16 * (xs.length : ℝ) * roundingUnit b * dotWeight xs +
              4 * roundingUnit b * (‖p.1‖ * ‖p.2‖) := by
      nlinarith [htri, htriTail, haddWeighted, htailError, hproductError]
    have huS : 0 ≤ roundingUnit b * dotWeight xs := mul_nonneg hu hS
    have huP : 0 ≤ roundingUnit b * (‖p.1‖ * ‖p.2‖) := mul_nonneg hu hP
    have hkuP : 0 ≤ (xs.length : ℝ) * roundingUnit b * (‖p.1‖ * ‖p.2‖) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hu) hP
    have hcoefficient :
        roundingUnit b * (5 * dotWeight xs + 2 * (‖p.1‖ * ‖p.2‖)) +
            16 * (xs.length : ℝ) * roundingUnit b * dotWeight xs +
              4 * roundingUnit b * (‖p.1‖ * ‖p.2‖) ≤
          16 * ((xs.length : ℝ) + 1) * roundingUnit b *
            (dotWeight xs + ‖p.1‖ * ‖p.2‖) := by
      nlinarith [huS, huP, hkuP]
    simpa only [roundedDot, exactDot, dotWeight, List.length_cons,
      Nat.cast_add, Nat.cast_one] using hlocalTotal.trans hcoefficient

theorem exactDot_ofFn {n : ℕ} (v : Fin n → ℂ × ℂ) :
    exactDot (List.ofFn v) = ∑ k, (v k).1 * (v k).2 := by
  simp only [exactDot_eq_sum, List.map_ofFn, List.sum_ofFn, Function.comp_apply]

theorem dotWeight_ofFn {n : ℕ} (v : Fin n → ℂ × ℂ) :
    dotWeight (List.ofFn v) = ∑ k, ‖(v k).1‖ * ‖(v k).2‖ := by
  simp only [dotWeight_eq_sum, List.map_ofFn, List.sum_ofFn, Function.comp_apply]

/-- The finite-index form used for an entry of a matrix product. -/
theorem roundedDot_ofFn_error (b : ℕ) (hb : 2 ≤ b) {n : ℕ}
    (v : Fin n → ℂ × ℂ) (hsmall : (n : ℝ) * roundingUnit b ≤ 1 / 4) :
    ‖roundedDot b (List.ofFn v) - ∑ k, (v k).1 * (v k).2‖ ≤
      16 * (n : ℝ) * roundingUnit b * (∑ k, ‖(v k).1‖ * ‖(v k).2‖) := by
  have h := roundedDot_error b hb (List.ofFn v)
    (by simpa only [List.length_ofFn] using hsmall)
  simpa only [List.length_ofFn, exactDot_ofFn, dotWeight_ofFn] using h

end SchurFormal
