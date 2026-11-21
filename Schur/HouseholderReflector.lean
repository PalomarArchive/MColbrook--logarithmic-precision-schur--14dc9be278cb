module

public import Schur.HouseholderRounded
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Tactic

/-! The exact rank-one map associated with the computed Householder vector.
The scalar dot products and component updates are handled separately. -/

public section

namespace SchurFormal

open InnerProductSpace

section Operator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

@[expose] noncomputable def qrReflectorMap (w : E) : E →L[ℂ] E :=
  ContinuousLinearMap.id ℂ E - (2 : ℂ) • rankOne ℂ w w

theorem rankOne_self_difference_norm (z w : E) :
    ‖rankOne ℂ z z - rankOne ℂ w w‖ ≤ ‖z - w‖ * (‖z‖ + ‖w‖) := by
  have hid : rankOne ℂ z z - rankOne ℂ w w =
      rankOne ℂ (z - w) z + rankOne ℂ w (z - w) := by
    ext y
    simp only [sub_apply, add_apply,
      rankOne_apply, inner_sub_left, sub_smul]
    module
  rw [hid]
  have h := norm_add_le (rankOne ℂ (z - w) z) (rankOne ℂ w (z - w))
  simp only [norm_rankOne] at h
  nlinarith

theorem qrReflectorMap_difference_norm (z w : E) :
    ‖qrReflectorMap z - qrReflectorMap w‖ ≤
      2 * ‖z - w‖ * (‖z‖ + ‖w‖) := by
  have hid : qrReflectorMap z - qrReflectorMap w =
      (-2 : ℂ) • (rankOne ℂ z z - rankOne ℂ w w) := by
    unfold qrReflectorMap
    module
  rw [hid, norm_smul]
  norm_num only [norm_neg, Complex.norm_ofNat]
  have h := rankOne_self_difference_norm z w
  nlinarith

theorem qrReflectorMap_unit_apply [CompleteSpace E] (w y : E) (hw : ‖w‖ = 1) :
    qrReflectorMap w y = exactHouseholder w y := by
  rw [exactHouseholder_unit_formula w y hw]
  simp [qrReflectorMap, rankOne_apply, mul_smul]

end Operator

theorem qrRoundedHouseholder_reflector_error (b : ℕ) (hb : 2 ≤ b) {n : ℕ}
    (k : Fin n) (x : EuclideanSpace ℂ (Fin n)) (hx : x ≠ 0)
    (hsmall : (n : ℝ) * roundingUnit b ≤ 1 / 1024) :
    ‖qrReflectorMap (qrRoundedHouseholderUnit b k x) -
      qrReflectorMap (householderUnitVector (PiLp.single 2 k (1 : ℂ)) x)‖ ≤
      2048 * (n : ℝ) * roundingUnit b := by
  let z := qrRoundedHouseholderUnit b k x
  let w := householderUnitVector (PiLp.single 2 k (1 : ℂ)) x
  have hu : 0 ≤ roundingUnit b := (roundingUnit_pos b).le
  have hw : ‖w‖ = 1 := householderUnitVector_norm _ x (by simp) hx
  have he : ‖z - w‖ ≤ 256 * (n : ℝ) * roundingUnit b :=
    qrRoundedHouseholderUnit_error b hb k x hx (hsmall.trans (by norm_num))
  have hz : ‖z‖ ≤ 5 / 4 := by
    have ht := norm_add_le (z - w) w
    rw [sub_add_cancel, hw] at ht
    nlinarith
  have hfactor : ‖z‖ + ‖w‖ ≤ 9 / 4 := by rw [hw]; linarith
  have hproduct := mul_le_mul he hfactor (add_nonneg (norm_nonneg z) (norm_nonneg w))
    (by positivity : 0 ≤ 256 * (n : ℝ) * roundingUnit b)
  have h := qrReflectorMap_difference_norm z w
  change ‖qrReflectorMap z - qrReflectorMap w‖ ≤ _
  nlinarith

end SchurFormal
