module

public import Schur.ComplexRounding
public import Schur.SpectralNorm
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic

/-! The scalar norm kernel used in Householder QR. Each real multiplication,
addition and square root is rounded by the model's concrete roundBits. -/

public section

namespace SchurFormal

@[expose] noncomputable def qrRoundReal (b : ℕ) (x : ℝ) : ℝ :=
  realValue (roundBits b x)

theorem qrRoundReal_error (b : ℕ) (hb : 2 ≤ b) (x : ℝ) :
    |qrRoundReal b x - x| ≤ roundingUnit b * |x| :=
  (roundBits_correct b hb x).2

theorem qrRoundReal_zero (b : ℕ) : qrRoundReal b 0 = 0 := by
  simp [qrRoundReal, roundBits, floatZero, realValue]

theorem qrRoundReal_nonneg (b : ℕ) (hb : 2 ≤ b) (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ qrRoundReal b x := by
  have h := (abs_le.mp (qrRoundReal_error b hb x)).1
  rw [abs_of_nonneg hx] at h
  have hu := roundingUnit_le_quarter b hb
  nlinarith [mul_le_mul_of_nonneg_right hu hx]

theorem qrRoundReal_pos (b : ℕ) (hb : 2 ≤ b) (x : ℝ) (hx : 0 < x) :
    0 < qrRoundReal b x := by
  have h := (abs_le.mp (qrRoundReal_error b hb x)).1
  rw [abs_of_pos hx] at h
  have hu := roundingUnit_le_quarter b hb
  nlinarith [mul_le_mul_of_nonneg_right hu hx.le]

theorem qrRoundReal_eq_zero_iff (b : ℕ) (hb : 2 ≤ b) (x : ℝ) (hx : 0 ≤ x) :
    qrRoundReal b x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hn
    have hp := qrRoundReal_pos b hb x (lt_of_le_of_ne hx (Ne.symm hn))
    linarith
  · intro h
    simp [h, qrRoundReal_zero]

@[expose] noncomputable def qrRoundedAbsSq (b : ℕ) (z : ℂ) : ℝ :=
  qrRoundReal b (qrRoundReal b (z.re ^ 2) + qrRoundReal b (z.im ^ 2))

theorem qrRoundedAbsSq_nonneg (b : ℕ) (hb : 2 ≤ b) (z : ℂ) :
    0 ≤ qrRoundedAbsSq b z := by
  apply qrRoundReal_nonneg b hb
  exact add_nonneg (qrRoundReal_nonneg b hb _ (sq_nonneg _))
    (qrRoundReal_nonneg b hb _ (sq_nonneg _))

theorem qrRoundedAbsSq_error (b : ℕ) (hb : 2 ≤ b) (z : ℂ) :
    |qrRoundedAbsSq b z - ‖z‖ ^ 2| ≤ 3 * roundingUnit b * ‖z‖ ^ 2 := by
  let u := roundingUnit b
  let a := z.re ^ 2
  let d := z.im ^ 2
  let A := qrRoundReal b a
  let D := qrRoundReal b d
  have ha : 0 ≤ a := sq_nonneg _
  have hd : 0 ≤ d := sq_nonneg _
  have hA : 0 ≤ A := qrRoundReal_nonneg b hb a ha
  have hD : 0 ≤ D := qrRoundReal_nonneg b hb d hd
  have heA : |A - a| ≤ u * a := by
    simpa only [A, u, abs_of_nonneg ha] using qrRoundReal_error b hb a
  have heD : |D - d| ≤ u * d := by
    simpa only [D, u, abs_of_nonneg hd] using qrRoundReal_error b hb d
  have heS : |qrRoundReal b (A + D) - (A + D)| ≤ u * (A + D) := by
    simpa only [u, abs_of_nonneg (add_nonneg hA hD)] using qrRoundReal_error b hb (A + D)
  have hsum : |(A + D) - (a + d)| ≤ u * (a + d) := by
    have htri := abs_add_le (A - a) (D - d)
    have hid : (A - a) + (D - d) = (A + D) - (a + d) := by ring
    rw [hid] at htri
    linarith
  have hAD : A + D ≤ (1 + u) * (a + d) := by
    have h := (abs_le.mp hsum).2
    linarith
  have hu : 0 ≤ u := (roundingUnit_pos b).le
  have hquarter : u ≤ 1 / 4 := roundingUnit_le_quarter b hb
  have hupper : u * (A + D) ≤ u * ((1 + u) * (a + d)) :=
    mul_le_mul_of_nonneg_left hAD hu
  have htri := abs_add_le (qrRoundReal b (A + D) - (A + D)) ((A + D) - (a + d))
  have hid : (qrRoundReal b (A + D) - (A + D)) + ((A + D) - (a + d)) =
      qrRoundReal b (A + D) - (a + d) := by ring
  rw [hid] at htri
  have hcoeff : u * (1 + u) + u ≤ 3 * u := by nlinarith
  have hfinal := mul_le_mul_of_nonneg_right hcoeff (add_nonneg ha hd)
  have hnorm : ‖z‖ ^ 2 = a + d := by
    simp [a, d, Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hnorm]
  change |qrRoundReal b (A + D) - (a + d)| ≤ _
  nlinarith [htri, heS, hsum, hupper, hfinal]

theorem qrRoundedAbsSq_eq_zero_iff (b : ℕ) (hb : 2 ≤ b) (z : ℂ) :
    qrRoundedAbsSq b z = 0 ↔ z = 0 := by
  constructor
  · intro hz
    by_contra hn
    have hp : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hn)
    have h := qrRoundedAbsSq_error b hb z
    rw [hz, zero_sub, abs_neg, abs_of_pos hp] at h
    have hu := mul_le_mul_of_nonneg_right (roundingUnit_le_quarter b hb) hp.le
    nlinarith
  · intro hz
    simp [hz, qrRoundedAbsSq, qrRoundReal_zero]

@[expose] noncomputable def qrExactNormSq : List ℂ → ℝ
  | [] => 0
  | z :: xs => qrExactNormSq xs + ‖z‖ ^ 2

/-- This recursion visits the tail first. The public norm kernel reverses
the list, giving the usual left-to-right accumulation order. -/
@[expose] noncomputable def qrNormSqAux (b : ℕ) : List ℂ → ℝ
  | [] => 0
  | z :: xs => qrRoundReal b (qrNormSqAux b xs + qrRoundedAbsSq b z)

theorem qrExactNormSq_nonneg (xs : List ℂ) : 0 ≤ qrExactNormSq xs := by
  induction xs with
  | nil => simp [qrExactNormSq]
  | cons z xs ih => exact add_nonneg ih (sq_nonneg _)

theorem qrNormSqAux_nonneg (b : ℕ) (hb : 2 ≤ b) (xs : List ℂ) :
    0 ≤ qrNormSqAux b xs := by
  induction xs with
  | nil => simp [qrNormSqAux]
  | cons z xs ih =>
    exact qrRoundReal_nonneg b hb _ (add_nonneg ih (qrRoundedAbsSq_nonneg b hb z))

theorem qrNormSqAux_eq_zero_iff (b : ℕ) (hb : 2 ≤ b) (xs : List ℂ) :
    qrNormSqAux b xs = 0 ↔ ∀ z ∈ xs, z = 0 := by
  induction xs with
  | nil => simp [qrNormSqAux]
  | cons z xs ih =>
    rw [qrNormSqAux, qrRoundReal_eq_zero_iff b hb _
      (add_nonneg (qrNormSqAux_nonneg b hb xs) (qrRoundedAbsSq_nonneg b hb z)),
      add_eq_zero_iff_of_nonneg (qrNormSqAux_nonneg b hb xs) (qrRoundedAbsSq_nonneg b hb z),
      ih, qrRoundedAbsSq_eq_zero_iff b hb]
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

theorem qrNormSqAux_error (b : ℕ) (hb : 2 ≤ b) (xs : List ℂ)
    (hsmall : (xs.length : ℝ) * roundingUnit b ≤ 1 / 4) :
    |qrNormSqAux b xs - qrExactNormSq xs| ≤
      8 * (xs.length : ℝ) * roundingUnit b * qrExactNormSq xs := by
  revert hsmall
  induction xs with
  | nil => simp [qrNormSqAux, qrExactNormSq]
  | cons z xs ih =>
    intro hsmall
    let u := roundingUnit b
    let S := qrExactNormSq xs
    let P := ‖z‖ ^ 2
    let A := qrNormSqAux b xs
    let D := qrRoundedAbsSq b z
    have hu : 0 ≤ u := (roundingUnit_pos b).le
    have hS : 0 ≤ S := qrExactNormSq_nonneg xs
    have hP : 0 ≤ P := sq_nonneg _
    have hA : 0 ≤ A := qrNormSqAux_nonneg b hb xs
    have hD : 0 ≤ D := qrRoundedAbsSq_nonneg b hb z
    have hcons : ((xs.length : ℝ) + 1) * u ≤ 1 / 4 := by
      simpa only [u, List.length_cons, Nat.cast_add, Nat.cast_one] using hsmall
    have htail : (xs.length : ℝ) * roundingUnit b ≤ 1 / 4 := by
      change (xs.length : ℝ) * u ≤ _
      nlinarith
    have heA : |A - S| ≤ 8 * (xs.length : ℝ) * u * S := ih htail
    have heD : |D - P| ≤ 3 * u * P := qrRoundedAbsSq_error b hb z
    have hAnorm : A ≤ 3 * S := by
      have h := (abs_le.mp heA).2
      have hw := mul_le_mul_of_nonneg_right htail hS
      change (xs.length : ℝ) * u * S ≤ _ at hw
      nlinarith
    have hDnorm : D ≤ 2 * P := by
      have h := (abs_le.mp heD).2
      have hq := mul_le_mul_of_nonneg_right (roundingUnit_le_quarter b hb) hP
      change u * P ≤ _ at hq
      nlinarith
    have heAdd : |qrRoundReal b (A + D) - (A + D)| ≤ u * (3 * S + 2 * P) := by
      have h := qrRoundReal_error b hb (A + D)
      rw [abs_of_nonneg (add_nonneg hA hD)] at h
      exact h.trans (mul_le_mul_of_nonneg_left (add_le_add hAnorm hDnorm) hu)
    have htri1 := abs_add_le (A - S) (D - P)
    have htri2 := abs_add_le (qrRoundReal b (A + D) - (A + D)) ((A - S) + (D - P))
    have hid : (qrRoundReal b (A + D) - (A + D)) + ((A - S) + (D - P)) =
        qrRoundReal b (A + D) - (S + P) := by ring
    rw [hid] at htri2
    have huS : 0 ≤ u * S := mul_nonneg hu hS
    have huP : 0 ≤ u * P := mul_nonneg hu hP
    have hkuP : 0 ≤ (xs.length : ℝ) * u * P := by positivity
    have hresult : |qrRoundReal b (A + D) - (S + P)| ≤
        8 * ((xs.length : ℝ) + 1) * u * (S + P) := by
      nlinarith [htri1, htri2, heA, heD, heAdd, huS, huP, hkuP]
    simpa only [qrNormSqAux, qrExactNormSq, List.length_cons, Nat.cast_add,
      Nat.cast_one] using hresult

theorem sqrt_relative_error (s t α : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hα : 0 ≤ α) (he : |t - s| ≤ α * s) :
    |Real.sqrt t - Real.sqrt s| ≤ α * Real.sqrt s := by
  by_cases hs0 : s = 0
  · have ht0 : t = 0 := by
      have htle : t ≤ 0 := by simpa [hs0, abs_of_nonneg ht] using he
      exact le_antisymm htle ht
    simp [hs0, ht0]
  · have hspos : 0 < Real.sqrt s := Real.sqrt_pos.2 (lt_of_le_of_ne hs (Ne.symm hs0))
    have hfactor : (Real.sqrt t - Real.sqrt s) * (Real.sqrt t + Real.sqrt s) = t - s := by
      nlinarith [Real.sq_sqrt hs, Real.sq_sqrt ht]
    have hprod : |Real.sqrt t - Real.sqrt s| * (Real.sqrt t + Real.sqrt s) ≤ α * s := by
      rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg t) (Real.sqrt_nonneg s)),
        ← abs_mul, hfactor]
      exact he
    have hden : Real.sqrt s ≤ Real.sqrt t + Real.sqrt s := by
      linarith [Real.sqrt_nonneg t]
    have hc := (mul_le_mul_of_nonneg_left hden (abs_nonneg (Real.sqrt t - Real.sqrt s))).trans hprod
    have hsquare := Real.sq_sqrt hs
    nlinarith

theorem qrExactNormSq_eq_sum (xs : List ℂ) :
    qrExactNormSq xs = (xs.map (fun z => ‖z‖ ^ 2)).sum := by
  induction xs with
  | nil => simp [qrExactNormSq]
  | cons z xs ih => simp only [qrExactNormSq, List.map_cons, List.sum_cons, ih]; ring

theorem qrExactNormSq_reverse (xs : List ℂ) :
    qrExactNormSq xs.reverse = qrExactNormSq xs := by
  simp [qrExactNormSq_eq_sum, List.map_reverse]

@[expose] noncomputable def qrRoundedNorm (b : ℕ) (xs : List ℂ) : ℝ :=
  qrRoundReal b (Real.sqrt (qrNormSqAux b xs.reverse))

theorem qrRoundedNorm_nonneg (b : ℕ) (hb : 2 ≤ b) (xs : List ℂ) :
    0 ≤ qrRoundedNorm b xs :=
  qrRoundReal_nonneg b hb _ (Real.sqrt_nonneg _)

theorem qrRoundedNorm_eq_zero_iff (b : ℕ) (hb : 2 ≤ b) (xs : List ℂ) :
    qrRoundedNorm b xs = 0 ↔ ∀ z ∈ xs, z = 0 := by
  rw [qrRoundedNorm, qrRoundReal_eq_zero_iff b hb _ (Real.sqrt_nonneg _),
    Real.sqrt_eq_zero (qrNormSqAux_nonneg b hb xs.reverse), qrNormSqAux_eq_zero_iff b hb]
  simp

theorem qrRoundedNorm_error (b : ℕ) (hb : 2 ≤ b) (xs : List ℂ)
    (hsmall : (xs.length : ℝ) * roundingUnit b ≤ 1 / 4) :
    |qrRoundedNorm b xs - Real.sqrt (qrExactNormSq xs)| ≤
      16 * (xs.length : ℝ) * roundingUnit b * Real.sqrt (qrExactNormSq xs) := by
  by_cases hempty : xs = []
  · simp [hempty, qrRoundedNorm, qrNormSqAux, qrExactNormSq, qrRoundReal_zero]
  · let u := roundingUnit b
    let m : ℝ := xs.length
    let s := qrExactNormSq xs
    let t := qrNormSqAux b xs.reverse
    have hu : 0 ≤ u := (roundingUnit_pos b).le
    have hm : 1 ≤ m := by
      have hnat : 1 ≤ xs.length := Nat.succ_le_of_lt (List.length_pos_iff.mpr hempty)
      change (1 : ℝ) ≤ (xs.length : ℝ)
      exact_mod_cast hnat
    have hs : 0 ≤ s := qrExactNormSq_nonneg xs
    have ht : 0 ≤ t := qrNormSqAux_nonneg b hb xs.reverse
    have he : |t - s| ≤ 8 * m * u * s := by
      simpa [t, s, m, u, qrExactNormSq_reverse] using
        qrNormSqAux_error b hb xs.reverse (by simpa using hsmall)
    have hsqrt := sqrt_relative_error s t (8 * m * u) hs ht (by positivity) he
    have hroot : Real.sqrt t ≤ (1 + 8 * m * u) * Real.sqrt s := by
      have h := (abs_le.mp hsqrt).2
      linarith
    have heround : |qrRoundReal b (Real.sqrt t) - Real.sqrt t| ≤
        u * ((1 + 8 * m * u) * Real.sqrt s) := by
      have h := qrRoundReal_error b hb (Real.sqrt t)
      rw [abs_of_nonneg (Real.sqrt_nonneg t)] at h
      exact h.trans (mul_le_mul_of_nonneg_left hroot hu)
    have htri := abs_add_le (qrRoundReal b (Real.sqrt t) - Real.sqrt t)
      (Real.sqrt t - Real.sqrt s)
    rw [sub_add_sub_cancel] at htri
    have hquarter : u ≤ 1 / 4 := roundingUnit_le_quarter b hb
    have hmu : u ≤ m * u := by nlinarith
    have hcoeff : u * (1 + 8 * m * u) + 8 * m * u ≤ 16 * m * u := by
      have hsq := mul_le_mul_of_nonneg_left hquarter (by positivity : 0 ≤ m * u)
      nlinarith
    have hweighted := mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg s)
    change |qrRoundReal b (Real.sqrt t) - Real.sqrt s| ≤ 16 * m * u * Real.sqrt s
    nlinarith [htri, hsqrt, heround, hweighted]

theorem qrExactNormSq_ofFn {n : ℕ} (x : Fin n → ℂ) :
    qrExactNormSq (List.ofFn x) = ∑ i, ‖x i‖ ^ 2 := by
  simp [qrExactNormSq_eq_sum, List.map_ofFn, List.sum_ofFn]

theorem qrRoundedNorm_ofFn_error (b : ℕ) (hb : 2 ≤ b) {n : ℕ}
    (x : Fin n → ℂ) (hsmall : (n : ℝ) * roundingUnit b ≤ 1 / 4) :
    |qrRoundedNorm b (List.ofFn x) - euclideanNorm x| ≤
      16 * (n : ℝ) * roundingUnit b * euclideanNorm x := by
  have heq : Real.sqrt (qrExactNormSq (List.ofFn x)) = euclideanNorm x := by
    rw [qrExactNormSq_ofFn, euclideanNorm]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    simp [Complex.sq_norm, Complex.normSq_apply]
  simpa only [List.length_ofFn, heq] using
    qrRoundedNorm_error b hb (List.ofFn x) (by simpa using hsmall)

end SchurFormal
