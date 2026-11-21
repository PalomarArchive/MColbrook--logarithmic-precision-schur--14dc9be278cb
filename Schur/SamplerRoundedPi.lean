module

public import Schur.SamplerOddRoundoff
public import Schur.SamplerLogInput
public import Schur.SamplerArctanTruncation
public import Mathlib.Tactic

/-! Concrete rounded reciprocal-arctangent and Machin recurrences.
The powers of two are exact shifts. The final difference is rounded. -/

public section

namespace SchurFormal

@[expose] noncomputable def samplerAtanReciprocal (b J : ℕ) (d : ℝ) : ℝ :=
  let w := qrRoundReal b (1 / d)
  (samplerOddStates b w (qrRoundReal b (w ^ 2)) (fun j => decide (Odd j)) J).2

@[expose] noncomputable def samplerRoundedPi (b J : ℕ) : ℝ :=
  qrRoundReal b (16 * samplerAtanReciprocal b J 5 - 4 * samplerAtanReciprocal b J 239)

theorem samplerSigned_odd (j : ℕ) (x : ℝ) :
    samplerSigned (decide (Odd j)) x = (-1 : ℝ) ^ j * x := by
  by_cases h : Odd j
  · have hp : (-1 : ℝ) ^ j = -1 := by simpa only [one_pow] using h.neg_pow (1 : ℝ)
    simp [samplerSigned, h, hp]
  · have he : Even j := (Nat.even_or_odd j).resolve_right h
    have hp : (-1 : ℝ) ^ j = 1 := by simpa only [one_pow] using he.neg_pow (1 : ℝ)
    simp [samplerSigned, h, hp]

theorem samplerOddExactSum_arctan (J : ℕ) (x : ℝ) :
    samplerOddExactSum x (fun j => decide (Odd j)) J = samplerArctanSeries J x := by
  unfold samplerOddExactSum samplerArctanSeries
  apply Finset.sum_congr rfl
  intro j hj
  rw [samplerSigned_odd]
  ring

theorem samplerAtanReciprocal_input (b : ℕ) (hb : 2 ≤ b) (d : ℝ)
    (hd : 5 ≤ d) (hu : roundingUnit b ≤ 1 / 64) :
    |qrRoundReal b (1 / d)| ≤ 1 / 2 ∧ |1 / d| ≤ 1 / 3 ∧
      |qrRoundReal b (1 / d) - 1 / d| ≤ 4 * roundingUnit b := by
  have hd0 : 0 < d := by linarith
  have hx : |1 / d| ≤ 1 / 5 := by
    rw [abs_of_pos (one_div_pos.mpr hd0)]
    exact one_div_le_one_div_of_le (by norm_num) hd
  have hu0 := (roundingUnit_pos b).le
  have he := qrRoundReal_error b hb (1 / d)
  have hw := mul_le_mul_of_nonneg_left hx hu0
  have hnorm := abs_add_le (qrRoundReal b (1 / d) - 1 / d) (1 / d)
  rw [sub_add_cancel] at hnorm
  exact ⟨by nlinarith, by linarith, by nlinarith⟩

theorem samplerAtanReciprocal_roundoff (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (d : ℝ)
    (hd : 5 ≤ d) (hu : roundingUnit b ≤ 1 / 64)
    (hsmall : (J : ℝ) * roundingUnit b ≤ 1 / 64) :
    |samplerAtanReciprocal b J d - samplerArctanSeries J (1 / d)| ≤
      32 * (J : ℝ) ^ 2 * roundingUnit b := by
  obtain ⟨hw, ht, hew⟩ := samplerAtanReciprocal_input b hb d hd hu
  obtain ⟨hr, her⟩ := samplerOddRatio_bounds b hb (qrRoundReal b (1 / d)) (1 / d) hu hw ht hew
  simpa only [samplerAtanReciprocal, samplerOddExactSum_arctan] using
    samplerOddStates_sum_error b hb (qrRoundReal b (1 / d))
      (qrRoundReal b ((qrRoundReal b (1 / d)) ^ 2)) (1 / d)
      (fun j => decide (Odd j)) J hu hsmall hw hr ht hew her

theorem samplerAtanReciprocal_abs (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (d : ℝ)
    (hd : 5 ≤ d) (hu : roundingUnit b ≤ 1 / 64)
    (hsmall : (J : ℝ) * roundingUnit b ≤ 1 / 64)
    (hsmall2 : (J : ℝ) ^ 2 * roundingUnit b ≤ 1 / 64) :
    |samplerAtanReciprocal b J d| ≤ (J : ℝ) + 1 := by
  have he := samplerAtanReciprocal_roundoff b hb J d hd hu hsmall
  have ht : |samplerArctanSeries J (1 / d)| ≤ (J : ℝ) := by
    rw [← samplerOddExactSum_arctan]
    exact samplerOddExactSum_abs _ _ (by
      have h := (samplerAtanReciprocal_input b hb d hd hu).2.1
      linarith) J
  have htri := abs_add_le (samplerAtanReciprocal b J d - samplerArctanSeries J (1 / d))
    (samplerArctanSeries J (1 / d))
  rw [sub_add_cancel] at htri
  nlinarith

theorem samplerRoundedPi_roundoff (b : ℕ) (hb : 2 ≤ b) (J : ℕ)
    (hu : roundingUnit b ≤ 1 / 64)
    (hsmall : (J : ℝ) * roundingUnit b ≤ 1 / 64)
    (hsmall2 : (J : ℝ) ^ 2 * roundingUnit b ≤ 1 / 64) :
    |samplerRoundedPi b J - samplerMachinSeries J| ≤
      4096 * ((J : ℝ) + 1) ^ 2 * roundingUnit b := by
  have hu0 := (roundingUnit_pos b).le
  have h5 := samplerAtanReciprocal_roundoff b hb J 5 (by norm_num) hu hsmall
  have h239 := samplerAtanReciprocal_roundoff b hb J 239 (by norm_num) hu hsmall
  have hn5 := samplerAtanReciprocal_abs b hb J 5 (by norm_num) hu hsmall hsmall2
  have hn239 := samplerAtanReciprocal_abs b hb J 239 (by norm_num) hu hsmall hsmall2
  let A := 16 * samplerAtanReciprocal b J 5 - 4 * samplerAtanReciprocal b J 239
  have hA : |A| ≤ 20 * ((J : ℝ) + 1) := by
    have h := abs_sub (16 * samplerAtanReciprocal b J 5) (4 * samplerAtanReciprocal b J 239)
    rw [abs_mul, abs_mul] at h
    norm_num at h
    dsimp [A]
    linarith
  have hR : |qrRoundReal b A - A| ≤ 20 * ((J : ℝ) + 1) * roundingUnit b := by
    have h := mul_le_mul_of_nonneg_left hA hu0
    exact (qrRoundReal_error b hb A).trans (by nlinarith)
  have hE : |A - samplerMachinSeries J| ≤ 640 * (J : ℝ) ^ 2 * roundingUnit b := by
    have hid : A - samplerMachinSeries J =
        16 * (samplerAtanReciprocal b J 5 - samplerArctanSeries J (1 / 5)) -
          4 * (samplerAtanReciprocal b J 239 - samplerArctanSeries J (1 / 239)) := by
      dsimp [A, samplerMachinSeries]
      ring
    rw [hid]
    have h := abs_sub (16 * (samplerAtanReciprocal b J 5 - samplerArctanSeries J (1 / 5)))
      (4 * (samplerAtanReciprocal b J 239 - samplerArctanSeries J (1 / 239)))
    rw [abs_mul, abs_mul] at h
    norm_num at h
    linarith
  have ht := abs_add_le (qrRoundReal b A - A) (A - samplerMachinSeries J)
  have hid : (qrRoundReal b A - A) + (A - samplerMachinSeries J) =
    qrRoundReal b A - samplerMachinSeries J := by ring
  rw [hid] at ht
  change |qrRoundReal b A - samplerMachinSeries J| ≤ _
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ J) hu0]

theorem samplerRoundedPi_error (b : ℕ) (hb : 2 ≤ b) (J : ℕ)
    (hu : roundingUnit b ≤ 1 / 64)
    (hsmall : (J : ℝ) * roundingUnit b ≤ 1 / 64)
    (hsmall2 : (J : ℝ) ^ 2 * roundingUnit b ≤ 1 / 64) :
    |samplerRoundedPi b J - Real.pi| ≤
      4096 * ((J : ℝ) + 1) ^ 2 * roundingUnit b + 20 * (1 / 25 : ℝ) ^ J := by
  exact (abs_sub_le (samplerRoundedPi b J) (samplerMachinSeries J) Real.pi).trans
    (add_le_add (samplerRoundedPi_roundoff b hb J hu hsmall hsmall2) (samplerMachinSeries_remainder J))

end SchurFormal
