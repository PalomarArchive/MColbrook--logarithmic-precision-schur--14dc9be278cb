module

public import Schur.SamplerReducedLog
public import Mathlib.Tactic

/-! The rounded range-reduction step of the finite logarithm. The exponent
is an integer and the reduced argument lies in [1,2]. The binary-binade
selection and exact integer loading are separate representation facts. -/

public section

namespace SchurFormal

@[expose] noncomputable def samplerRangeLog (b J : ℕ) (v : ℝ) (e : ℤ) : ℝ :=
  qrRoundReal b (samplerReducedLog b J v +
    qrRoundReal b ((e : ℝ) * samplerReducedLog b J 2))

theorem samplerReducedLog_abs (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (v : ℝ)
    (hv : 1 ≤ v) (hv2 : v ≤ 2) (hu : roundingUnit b ≤ 1 / 64)
    (hsmall : (J : ℝ) * roundingUnit b ≤ 1 / 64)
    (hsmall2 : (J : ℝ) ^ 2 * roundingUnit b ≤ 1 / 64) :
    |samplerReducedLog b J v| ≤ 3 := by
  have he := samplerReducedLog_error b hb J v hv hv2 hu hsmall
  have hlog0 := Real.log_nonneg hv
  have hlog1 : Real.log v ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by linarith : 0 < v)
    linarith
  have htail : (1 / 9 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have ht := abs_add_le (samplerReducedLog b J v - Real.log v) (Real.log v)
  rw [sub_add_cancel, abs_of_nonneg hlog0] at ht
  linarith

theorem samplerRangeLog_error (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (v : ℝ) (e : ℤ)
    (ell : ℝ) (hell : 0 ≤ ell) (he : |(e : ℝ)| ≤ ell)
    (hv : 1 ≤ v) (hv2 : v ≤ 2) (hu : roundingUnit b ≤ 1 / 64)
    (hsmall : (J : ℝ) * roundingUnit b ≤ 1 / 64)
    (hsmall2 : (J : ℝ) ^ 2 * roundingUnit b ≤ 1 / 64) :
    |samplerRangeLog b J v e - (Real.log v + (e : ℝ) * Real.log 2)| ≤
      128 * (ell + 1) * ((J : ℝ) + 1) ^ 2 * roundingUnit b +
        (ell + 1) * (1 / 9 : ℝ) ^ J := by
  let u := roundingUnit b
  let E := 64 * (J : ℝ) ^ 2 * u + (1 / 9 : ℝ) ^ J
  let L := samplerReducedLog b J v
  let D := samplerReducedLog b J 2
  let P := qrRoundReal b ((e : ℝ) * D)
  have hu0 : 0 ≤ u := (roundingUnit_pos b).le
  have hE0 : 0 ≤ E := by dsimp [E]; positivity
  have hL : |L - Real.log v| ≤ E := samplerReducedLog_error b hb J v hv hv2 hu hsmall
  have hD : |D - Real.log 2| ≤ E := samplerReducedLog_error b hb J 2 (by norm_num) (by norm_num) hu hsmall
  have hLn : |L| ≤ 3 := samplerReducedLog_abs b hb J v hv hv2 hu hsmall hsmall2
  have hDn : |D| ≤ 3 := samplerReducedLog_abs b hb J 2 (by norm_num) (by norm_num) hu hsmall hsmall2
  have heD : |(e : ℝ) * D| ≤ 3 * ell := by
    rw [abs_mul]
    have h := mul_le_mul he hDn (abs_nonneg D) hell
    nlinarith
  have hPerr : |P - (e : ℝ) * D| ≤ 3 * ell * u := by
    exact (qrRoundReal_error b hb _).trans (by
      have h := mul_le_mul_of_nonneg_left heD hu0
      dsimp [u] at *
      nlinarith)
  have hPn : |P| ≤ 4 * ell := by
    have ht := abs_add_le (P - (e : ℝ) * D) ((e : ℝ) * D)
    rw [sub_add_cancel] at ht
    have hw := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 3 * ell)
    dsimp [u] at *
    nlinarith
  have hProd : |(e : ℝ) * D - (e : ℝ) * Real.log 2| ≤ ell * E := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul he hD (abs_nonneg _) hell
  have hAdd : |qrRoundReal b (L + P) - (L + P)| ≤ u * (3 + 4 * ell) := by
    exact (qrRoundReal_error b hb _).trans
      (mul_le_mul_of_nonneg_left ((abs_add_le L P).trans (add_le_add hLn hPn)) hu0)
  have h1 := abs_add_le (P - (e : ℝ) * D) ((e : ℝ) * D - (e : ℝ) * Real.log 2)
  have hid1 : (P - (e : ℝ) * D) + ((e : ℝ) * D - (e : ℝ) * Real.log 2) =
      P - (e : ℝ) * Real.log 2 := by ring
  rw [hid1] at h1
  have h2 := abs_add_le (L - Real.log v) (P - (e : ℝ) * Real.log 2)
  have hid2 : (L - Real.log v) + (P - (e : ℝ) * Real.log 2) =
      (L + P) - (Real.log v + (e : ℝ) * Real.log 2) := by ring
  rw [hid2] at h2
  have h3 := abs_add_le (qrRoundReal b (L + P) - (L + P))
    ((L + P) - (Real.log v + (e : ℝ) * Real.log 2))
  have hid3 : (qrRoundReal b (L + P) - (L + P)) +
      ((L + P) - (Real.log v + (e : ℝ) * Real.log 2)) =
      qrRoundReal b (L + P) - (Real.log v + (e : ℝ) * Real.log 2) := by ring
  rw [hid3] at h3
  have hJ : (0 : ℝ) ≤ J := by positivity
  have hJ2 : (J : ℝ) ^ 2 ≤ ((J : ℝ) + 1) ^ 2 := by nlinarith
  have hJ1 : (1 : ℝ) ≤ ((J : ℝ) + 1) ^ 2 := by nlinarith
  have hw1 := mul_le_mul_of_nonneg_left hJ2 (by positivity : (0 : ℝ) ≤ (ell + 1) * u)
  have hw2 := mul_le_mul_of_nonneg_left hJ1 (by positivity : (0 : ℝ) ≤ (ell + 1) * u)
  change |qrRoundReal b (L + P) - (Real.log v + (e : ℝ) * Real.log 2)| ≤ _
  dsimp [E] at *
  nlinarith

theorem samplerRangeLog_error_original (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (v : ℝ) (e : ℤ)
    (ell : ℝ) (hell : 0 ≤ ell) (he : |(e : ℝ)| ≤ ell)
    (hv : 1 ≤ v) (hv2 : v ≤ 2) (hu : roundingUnit b ≤ 1 / 64)
    (hsmall : (J : ℝ) * roundingUnit b ≤ 1 / 64)
    (hsmall2 : (J : ℝ) ^ 2 * roundingUnit b ≤ 1 / 64) :
    |samplerRangeLog b J v e - Real.log (v * (2 : ℝ) ^ e)| ≤
      128 * (ell + 1) * ((J : ℝ) + 1) ^ 2 * roundingUnit b +
        (ell + 1) * (1 / 9 : ℝ) ^ J := by
  rw [Real.log_mul (by linarith : v ≠ 0) (by positivity : (2 : ℝ) ^ e ≠ 0), Real.log_zpow]
  exact samplerRangeLog_error b hb J v e ell hell he hv hv2 hu hsmall hsmall2

end SchurFormal
