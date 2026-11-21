module

public import Schur.ScalarOrbit
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The prescribed fixed Newton count

The two natural ceilings below are the manuscript's exact mathematical
j_* and N. For B≥4, K≥1 and 0<ε<1 both counts are positive. These results
establish scalar convergence at that count. They do not assert that a
floating-point parameter selector implements the exact ceiling functions.
-/

public section

namespace SchurFormal

@[expose] noncomputable def scalarSignCountJ (K ε : ℝ) : ℕ :=
  Nat.ceil (Real.log (8 * K / ε) / Real.log 2)

@[expose] noncomputable def scalarSignCountN (B : ℝ) (jstar : ℕ) : ℕ :=
  Nat.ceil (Real.log (B * (jstar : ℝ)) / Real.log 2)

/-- A real logarithm ceiling gives the required upward power-of-two bound. -/
theorem log2Ceil_power_bound (x : ℝ) (hx : 0 < x) :
    x ≤ (2 : ℝ) ^ Nat.ceil (Real.log x / Real.log 2) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc := Nat.le_ceil (Real.log x / Real.log 2)
  have hm := (div_le_iff₀ hlog).mp hc
  have he := Real.exp_le_exp.mpr hm
  rw [Real.exp_log hx, Real.exp_nat_mul,
    Real.exp_log (by norm_num : (0 : ℝ) < 2)] at he
  exact he

theorem scalarSignCountJ_pos (K ε : ℝ)
    (hK : 1 ≤ K) (hε : 0 < ε) (hε1 : ε < 1) :
    0 < scalarSignCountJ K ε := by
  have hratio : 1 < 8 * K / ε := by
    apply (lt_div_iff₀ hε).2
    nlinarith
  dsimp [scalarSignCountJ]
  apply Nat.ceil_pos.mpr
  exact div_pos (Real.log_pos hratio) (Real.log_pos (by norm_num))

theorem scalarSignCountN_pos (B : ℝ) (jstar : ℕ)
    (hB : 4 ≤ B) (hj : 1 ≤ jstar) : 0 < scalarSignCountN B jstar := by
  have hjReal : 1 ≤ (jstar : ℝ) := by exact_mod_cast hj
  have hratio : 1 < B * (jstar : ℝ) := by nlinarith
  dsimp [scalarSignCountN]
  apply Nat.ceil_pos.mpr
  exact div_pos (Real.log_pos hratio) (Real.log_pos (by norm_num))
/-- The Cayley margin and the prescribed power cap give exponential decay. -/
theorem cayleyPower_exp_bound (w : ℂ) (B : ℝ) (hB : 0 < B)
    (hmargin : 2 / B ≤ 1 - ‖w‖) (N jstar : ℕ)
    (hcount : B * (jstar : ℝ) ≤ (2 : ℝ) ^ N) :
    ‖w‖ ^ (2 ^ N) ≤ Real.exp (-2 * (jstar : ℝ)) := by
  have hbase : ‖w‖ ≤ Real.exp (-2 / B) := by
    calc
      ‖w‖ ≤ -2 / B + 1 := by rw [neg_div]; linarith
      _ ≤ Real.exp (-2 / B) := Real.add_one_le_exp _
  have hp : ‖w‖ ^ (2 ^ N) ≤ Real.exp (-2 / B) ^ (2 ^ N) :=
    pow_le_pow_left₀ (norm_nonneg w) hbase _
  rw [← Real.exp_nat_mul] at hp
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hp
  have hnegative : -2 / B ≤ 0 := by
    exact div_nonpos_of_nonpos_of_nonneg (by norm_num) hB.le
  have hmul := mul_le_mul_of_nonpos_right hcount hnegative
  have hcancel : (B * (jstar : ℝ)) * (-2 / B) = -2 * (jstar : ℝ) := by
    field_simp [ne_of_gt hB]
    <;> ring
  rw [hcancel] at hmul
  exact hp.trans (Real.exp_le_exp.mpr hmul)

/-- This is the manuscript's exponential-to-binary estimate for j_*≥1. -/
theorem exponential_count_bound (jstar : ℕ) (hj : 1 ≤ jstar) :
    Real.exp (-2 * (jstar : ℝ)) ≤ 1 / (2 * (2 : ℝ) ^ jstar) := by
  have hjReal : 1 ≤ (jstar : ℝ) := by exact_mod_cast hj
  have hlog : Real.log 2 ≤ 1 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog
    (show 0 ≤ (jstar : ℝ) + 1 by positivity)
  have harg : ((jstar : ℝ) + 1) * Real.log 2 ≤ 2 * (jstar : ℝ) := by linarith
  have hexp : Real.exp (((jstar : ℝ) + 1) * Real.log 2) = (2 : ℝ) ^ (jstar + 1) := by
    simpa only [Nat.cast_add, Nat.cast_one,
      Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
      Real.exp_nat_mul (Real.log 2) (jstar + 1)
  calc
    Real.exp (-2 * (jstar : ℝ)) = 1 / Real.exp (2 * (jstar : ℝ)) := by
      simp only [neg_mul, Real.exp_neg, one_div]
    _ ≤ 1 / Real.exp (((jstar : ℝ) + 1) * Real.log 2) :=
      div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) (Real.exp_le_exp.mpr harg)
    _ = 1 / (2 * (2 : ℝ) ^ jstar) := by
      rw [hexp, pow_succ]
      congr 1
      ring

/-- Scalar forward error for the two explicit sufficient integer power bounds. -/
theorem scalarNewton_count_error (z : ℂ) (K B ε : ℝ)
    (hz : 0 < z.re) (hK : 1 ≤ K) (hB : 0 < B)
    (hε : 0 < ε) (hε1 : ε < 1)
    (hmargin : 2 / B ≤ 1 - ‖scalarCayley z‖)
    (N jstar : ℕ) (hj : 1 ≤ jstar)
    (hJ : 8 * K / ε ≤ (2 : ℝ) ^ jstar)
    (hN : B * (jstar : ℝ) ≤ (2 : ℝ) ^ N) :
    ‖(scalarNewton^[N]) z - 1‖ ≤ ε / (4 * K) := by
  have hK0 : 0 < K := by linarith
  have hexp := cayleyPower_exp_bound (scalarCayley z) B hB hmargin N jstar hN
  have hbinary := exponential_count_bound jstar hj
  have hthreshold : 1 / (2 * (2 : ℝ) ^ jstar) ≤ ε / (16 * K) := by
    apply (div_le_div_iff₀ (by positivity : 0 < 2 * (2 : ℝ) ^ jstar)
      (by positivity : 0 < 16 * K)).2
    have hmul := (div_le_iff₀ hε).mp hJ
    nlinarith [hmul]
  have hv : ‖scalarCayley z‖ ^ (2 ^ N) ≤ ε / (16 * K) :=
    hexp.trans (hbinary.trans hthreshold)
  have hepsmall : ε / (16 * K) ≤ 1 / 16 := by
    apply (div_le_iff₀ (by positivity : 0 < 16 * K)).2
    nlinarith
  have hv0 : 0 ≤ ‖scalarCayley z‖ ^ (2 ^ N) := by positivity
  have hvhalf : ‖scalarCayley z‖ ^ (2 ^ N) ≤ 1 / 2 := by linarith
  calc
    ‖(scalarNewton^[N]) z - 1‖ ≤
        2 * ‖scalarCayley z‖ ^ (2 ^ N) / (1 - ‖scalarCayley z‖ ^ (2 ^ N)) :=
      scalarNewton_iterate_error_le z hz N
    _ ≤ 4 * ‖scalarCayley z‖ ^ (2 ^ N) := by
      apply (div_le_iff₀ (by linarith : 0 < 1 - ‖scalarCayley z‖ ^ (2 ^ N))).2
      nlinarith [mul_nonneg hv0 (show 0 ≤ 1 - 2 * ‖scalarCayley z‖ ^ (2 ^ N) by linarith)]
    _ ≤ 4 * (ε / (16 * K)) := mul_le_mul_of_nonneg_left hv (by norm_num)
    _ = ε / (4 * K) := by field_simp [ne_of_gt hK0]; ring

/-- The exact stated ceilings satisfy the integer power conditions. -/
theorem scalarNewton_prescribed_count_positive (z : ℂ) (R0 a K ε : ℝ)
    (hR : 1 ≤ R0) (ha : 0 < a) (hK : 1 ≤ K)
    (hε : 0 < ε) (hε1 : ε < 1)
    (hzNorm : ‖z‖ ≤ R0) (hzRe : a ≤ z.re) :
    ‖(scalarNewton^[scalarSignCountN (scalarOrbitBound R0 a) (scalarSignCountJ K ε)]) z - 1‖ ≤
      ε / (4 * K) := by
  have hB := scalarOrbitBound_pos R0 a hR ha
  have hj := scalarSignCountJ_pos K ε hK hε hε1
  have hJ : 8 * K / ε ≤ (2 : ℝ) ^ scalarSignCountJ K ε := by
    exact log2Ceil_power_bound (8 * K / ε) (by positivity)
  have hN : scalarOrbitBound R0 a * (scalarSignCountJ K ε : ℝ) ≤
      (2 : ℝ) ^ scalarSignCountN (scalarOrbitBound R0 a) (scalarSignCountJ K ε) := by
    exact log2Ceil_power_bound _ (mul_pos hB (Nat.cast_pos.mpr hj))
  exact scalarNewton_count_error z K (scalarOrbitBound R0 a) ε (by linarith)
    hK hB hε hε1 (scalarCayley_margin z R0 a hR ha hzNorm hzRe)
    _ _ (Nat.succ_le_of_lt hj) hJ hN

/-- Both half-planes attain the scalar sign error at the prescribed fixed count. -/
theorem scalarNewton_prescribed_count (z : ℂ) (R0 a K ε : ℝ)
    (hR : 1 ≤ R0) (ha : 0 < a) (ha1 : a ≤ 1) (hK : 1 ≤ K)
    (hε : 0 < ε) (hε1 : ε < 1)
    (hzNorm : ‖z‖ ≤ R0) (hzRe : a ≤ |z.re|) :
    ‖(scalarNewton^[scalarSignCountN (scalarOrbitBound R0 a) (scalarSignCountJ K ε)]) z -
      (if 0 < z.re then (1 : ℂ) else -1)‖ ≤ ε / (4 * K) := by
  by_cases hz : 0 < z.re
  · rw [if_pos hz]
    apply scalarNewton_prescribed_count_positive z R0 a K ε hR ha hK hε hε1 hzNorm
    simpa only [abs_of_pos hz] using hzRe
  · rw [if_neg hz]
    have hrez : z.re < 0 := by
      have hnonpos : z.re ≤ 0 := le_of_not_gt hz
      have hsep : a ≤ -z.re := by simpa only [abs_of_nonpos hnonpos] using hzRe
      linarith
    have hneg := scalarNewton_prescribed_count_positive (-z) R0 a K ε hR ha hK hε hε1
      (by simpa only [norm_neg] using hzNorm)
      (by simpa only [Complex.neg_re, abs_of_neg hrez] using hzRe)
    have hnorm :
        ‖(scalarNewton^[scalarSignCountN (scalarOrbitBound R0 a) (scalarSignCountJ K ε)]) (-z) - 1‖ =
        ‖(scalarNewton^[scalarSignCountN (scalarOrbitBound R0 a) (scalarSignCountJ K ε)]) z - (-1)‖ := by
      rw [scalarNewton_iterate_neg]
      have heq : -(scalarNewton^[scalarSignCountN (scalarOrbitBound R0 a) (scalarSignCountJ K ε)]) z - 1 =
          -((scalarNewton^[scalarSignCountN (scalarOrbitBound R0 a) (scalarSignCountJ K ε)]) z - (-1)) := by ring
      rw [heq, norm_neg]
    rwa [hnorm] at hneg

end SchurFormal
