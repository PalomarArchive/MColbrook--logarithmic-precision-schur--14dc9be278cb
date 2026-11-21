module

public import Schur.ComplexRounding
public import Mathlib.Tactic

/-! A concrete sequential sum uses one rounded addition per entry.
The error estimate follows from that recursion, without a free sum-kernel bound. -/

public section

namespace SchurFormal.RoundedSum

@[expose] noncomputable def exactSum : List ℂ → ℂ
  | [] => 0
  | x :: xs => exactSum xs + x

@[expose] noncomputable def roundedSum (b : ℕ) : List ℂ → ℂ
  | [] => 0
  | x :: xs => roundComplexAdd b (roundedSum b xs) x

@[expose] noncomputable def sumWeight : List ℂ → ℝ
  | [] => 0
  | x :: xs => sumWeight xs + ‖x‖

theorem sumWeight_nonneg (xs : List ℂ) : 0 ≤ sumWeight xs := by
  induction xs with
  | nil => simp [sumWeight]
  | cons x xs ih => exact add_nonneg ih (norm_nonneg x)

theorem exactSum_norm_le (xs : List ℂ) : ‖exactSum xs‖ ≤ sumWeight xs := by
  induction xs with
  | nil => simp [exactSum, sumWeight]
  | cons x xs ih => exact (norm_add_le _ _).trans (add_le_add ih (le_refl _))

theorem exactSum_eq_sum (xs : List ℂ) : exactSum xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [exactSum, List.sum_cons, ih] using add_comm xs.sum x

theorem sumWeight_eq_sum (xs : List ℂ) : sumWeight xs = (xs.map (fun z => ‖z‖)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sumWeight, List.map_cons, List.sum_cons, ih]
    exact add_comm _ _

theorem roundedSum_error (b : ℕ) (hb : 2 ≤ b) (xs : List ℂ)
    (hsmall : (xs.length : ℝ) * roundingUnit b ≤ 1 / 4) :
    ‖roundedSum b xs - exactSum xs‖ ≤ 16 * (xs.length : ℝ) * roundingUnit b * sumWeight xs := by
  revert hsmall
  induction xs with
  | nil => intro hsmall; simp [roundedSum, exactSum, sumWeight]
  | cons x xs ih =>
    intro hsmall
    have hu : 0 ≤ roundingUnit b := (roundingUnit_pos b).le
    have hS : 0 ≤ sumWeight xs := sumWeight_nonneg xs
    have hx : 0 ≤ ‖x‖ := norm_nonneg x
    have hcons : ((xs.length : ℝ) + 1) * roundingUnit b ≤ 1 / 4 := by
      simpa only [List.length_cons, Nat.cast_add, Nat.cast_one] using hsmall
    have htail : (xs.length : ℝ) * roundingUnit b ≤ 1 / 4 := by nlinarith
    have he := ih htail
    have ht := norm_add_le (roundedSum b xs - exactSum xs) (exactSum xs)
    simp only [sub_add_cancel] at ht
    have hn := exactSum_norm_le xs
    have hw := mul_le_mul_of_nonneg_right htail hS
    have hrounded : ‖roundedSum b xs‖ ≤ 5 * sumWeight xs := by nlinarith
    have ha := (roundComplexAdd_error b hb (roundedSum b xs) x).trans
      (mul_le_mul_of_nonneg_left (add_le_add hrounded (le_refl ‖x‖)) hu)
    have hid : roundComplexAdd b (roundedSum b xs) x - (exactSum xs + x) =
        (roundComplexAdd b (roundedSum b xs) x - (roundedSum b xs + x)) +
          (roundedSum b xs - exactSum xs) := by ring
    have htri := norm_add_le
      (roundComplexAdd b (roundedSum b xs) x - (roundedSum b xs + x))
      (roundedSum b xs - exactSum xs)
    rw [← hid] at htri
    have huS := mul_nonneg hu hS
    have hux := mul_nonneg hu hx
    have hkux := mul_nonneg (mul_nonneg (Nat.cast_nonneg xs.length) hu) hx
    have hcoef :
        roundingUnit b * (5 * sumWeight xs + ‖x‖) +
            16 * (xs.length : ℝ) * roundingUnit b * sumWeight xs ≤
          16 * ((xs.length : ℝ) + 1) * roundingUnit b * (sumWeight xs + ‖x‖) := by
      nlinarith
    have ht' : ‖roundComplexAdd b (roundedSum b xs) x - (exactSum xs + x)‖ ≤
        roundingUnit b * (5 * sumWeight xs + ‖x‖) +
          16 * (xs.length : ℝ) * roundingUnit b * sumWeight xs := by nlinarith
    simpa only [roundedSum, exactSum, sumWeight, List.length_cons, Nat.cast_add, Nat.cast_one]
      using ht'.trans hcoef

@[expose] noncomputable def roundedRealSum (b : ℕ) : List ℝ → ℝ
  | [] => 0
  | x :: xs => realValue (roundBits b (roundedRealSum b xs + x))

theorem roundedSum_ofReal_re (b : ℕ) (xs : List ℝ) :
    (roundedSum b (xs.map Complex.ofReal)).re = roundedRealSum b xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, roundedSum, roundedRealSum, roundComplexAdd, roundComplex,
      Complex.add_re, Complex.ofReal_re]
    rw [ih]

end SchurFormal.RoundedSum
