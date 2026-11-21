module

public import Schur.SamplerLogTruncation
public import Mathlib.Tactic

/-! Concrete rounded range-reduced logarithm arguments and their power
ratios. Every scalar arithmetic operation in the definitions is rounded. -/

public section

namespace SchurFormal

@[expose] noncomputable def samplerLogArgument (b : ℕ) (v : ℝ) : ℝ :=
  qrRoundReal b (qrRoundReal b (v - 1) / qrRoundReal b (v + 1))

theorem samplerLogArgument_bounds (b : ℕ) (hb : 2 ≤ b) (v : ℝ)
    (hv : 1 ≤ v) (hv2 : v ≤ 2) (hu : roundingUnit b ≤ 1 / 64) :
    1 ≤ qrRoundReal b (v + 1) ∧ |samplerLogArgument b v| ≤ 1 / 2 ∧
      |samplerLogArgument b v - (v - 1) / (v + 1)| ≤ 4 * roundingUnit b := by
  let u := roundingUnit b
  let a := v - 1
  let d := v + 1
  let A := qrRoundReal b a
  let D := qrRoundReal b d
  let t := a / d
  let z := A / D
  have hu0 : 0 ≤ u := (roundingUnit_pos b).le
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have hd0 : 0 < d := by dsimp [d]; linarith
  have hd3 : d ≤ 3 := by dsimp [d]; linarith
  have hd2 : 2 ≤ d := by dsimp [d]; linarith
  have hA : |A - a| ≤ u := by
    have h := qrRoundReal_error b hb a
    rw [abs_of_nonneg ha0] at h
    have hw := mul_le_mul_of_nonneg_left ha1 hu0
    dsimp [A, u] at *
    nlinarith
  have hD : |D - d| ≤ 3 * u := by
    have h := qrRoundReal_error b hb d
    rw [abs_of_pos hd0] at h
    have hw := mul_le_mul_of_nonneg_left hd3 hu0
    dsimp [D, u] at *
    nlinarith
  have hD1 : 1 ≤ D := by
    have hlo := (abs_le.mp hD).1
    dsimp [u] at *
    linarith
  have hD0 : 0 < D := by linarith
  obtain ⟨ht0, ht3⟩ := samplerLog_reduced_argument v hv hv2
  have ht : |t| ≤ 1 / 3 := by simpa only [t, a, d, abs_of_nonneg ht0] using ht3
  have htd : t * d = a := div_mul_cancel₀ a hd0.ne'
  have hzD : z * D = A := div_mul_cancel₀ A hD0.ne'
  have hid : (z - t) * D = (A - a) - t * (D - d) := by nlinarith [htd, hzD]
  have hmult : |t * (D - d)| ≤ u := by
    rw [abs_mul]
    have h := mul_le_mul ht hD (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 3)
    nlinarith
  have hprod : |z - t| * D ≤ 2 * u := by
    rw [← abs_of_pos hD0, ← abs_mul, hid]
    exact (abs_sub _ _).trans (by linarith)
  have hzt : |z - t| ≤ 2 * u := by nlinarith [abs_nonneg (z - t)]
  have hz : |z| ≤ 1 / 2 := by
    have h := abs_add_le (z - t) t
    rw [sub_add_cancel] at h
    dsimp [u] at *
    linarith
  have heR : |qrRoundReal b z - z| ≤ u / 2 := by
    exact (qrRoundReal_error b hb z).trans (by
      have h := mul_le_mul_of_nonneg_left hz hu0
      dsimp [u] at *
      nlinarith)
  have hfinal : |qrRoundReal b z - t| ≤ 4 * u := by
    have h := abs_add_le (qrRoundReal b z - z) (z - t)
    have he : (qrRoundReal b z - z) + (z - t) = qrRoundReal b z - t := by ring
    rw [he] at h
    linarith
  have hnorm : |qrRoundReal b z| ≤ 1 / 2 := by
    have h := abs_add_le (qrRoundReal b z - t) t
    rw [sub_add_cancel] at h
    dsimp [u] at *
    linarith
  exact ⟨hD1, hnorm, hfinal⟩

theorem samplerOddRatio_bounds (b : ℕ) (hb : 2 ≤ b) (w t : ℝ)
    (hu : roundingUnit b ≤ 1 / 64) (hw : |w| ≤ 1 / 2) (ht : |t| ≤ 1 / 3)
    (he : |w - t| ≤ 4 * roundingUnit b) :
    |qrRoundReal b (w ^ 2)| ≤ 1 / 3 ∧
      |qrRoundReal b (w ^ 2) - t ^ 2| ≤ 5 * roundingUnit b := by
  have hu0 := (roundingUnit_pos b).le
  have hw2 : w ^ 2 ≤ (1 / 4 : ℝ) := by nlinarith [sq_abs w, abs_nonneg w]
  have hR : |qrRoundReal b (w ^ 2) - w ^ 2| ≤ roundingUnit b / 4 := by
    have h := qrRoundReal_error b hb (w ^ 2)
    rw [abs_of_nonneg (sq_nonneg w)] at h
    nlinarith [mul_le_mul_of_nonneg_left hw2 hu0]
  have hwt : |w + t| ≤ 5 / 6 := (abs_add_le w t).trans (by linarith)
  have hsq : |w ^ 2 - t ^ 2| ≤ (10 / 3 : ℝ) * roundingUnit b := by
    rw [show w ^ 2 - t ^ 2 = (w - t) * (w + t) by ring, abs_mul]
    have h := mul_le_mul he hwt (abs_nonneg _) (by positivity : (0 : ℝ) ≤ 4 * roundingUnit b)
    nlinarith
  constructor
  · have h := abs_add_le (qrRoundReal b (w ^ 2) - w ^ 2) (w ^ 2)
    rw [sub_add_cancel, abs_of_nonneg (sq_nonneg w)] at h
    linarith
  · have h := abs_add_le (qrRoundReal b (w ^ 2) - w ^ 2) (w ^ 2 - t ^ 2)
    have hid : (qrRoundReal b (w ^ 2) - w ^ 2) + (w ^ 2 - t ^ 2) =
      qrRoundReal b (w ^ 2) - t ^ 2 := by ring
    rw [hid] at h
    linarith

end SchurFormal
