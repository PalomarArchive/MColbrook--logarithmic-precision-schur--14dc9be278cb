module

public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! A quantitative eigenvector correction is a contraction. The two operators
will be the reduced diagonal inverse and the perturbation in eigenvector
coordinates. No fixed point or eigenvector is assumed. -/

public section

open scoped NNReal

namespace SchurFormal.EigenvectorFixedPoint

set_option backward.isDefEq.respectTransparency false

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

@[expose] noncomputable def correctionMap (D E : F →L[ℂ] F)
    (ell : F →L[ℂ] ℂ) (u y : F) : F :=
  D ((ell (E (u + y))) • y - E (u + y))

theorem correctionMap_norm_bound (D E : F →L[ℂ] F)
    (ell : F →L[ℂ] ℂ) (hell : ‖ell‖ ≤ 1) (u : F) (hu : ‖u‖ ≤ 1) (y : F) :
    ‖correctionMap D E ell u y‖ ≤ ‖D‖ * ‖E‖ * (1 + ‖y‖) ^ 2 := by
  have hEy : ‖E (u + y)‖ ≤ ‖E‖ * (1 + ‖y‖) := by
    calc
      _ ≤ ‖E‖ * ‖u + y‖ := E.le_opNorm _
      _ ≤ ‖E‖ * (‖u‖ + ‖y‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
      _ ≤ ‖E‖ * (1 + ‖y‖) := by gcongr
  have hellE : ‖ell (E (u + y))‖ ≤ ‖E‖ * (1 + ‖y‖) := by
    calc
      _ ≤ ‖ell‖ * ‖E (u + y)‖ := ell.le_opNorm _
      _ ≤ 1 * (‖E‖ * (1 + ‖y‖)) := by gcongr
      _ = _ := one_mul _
  calc
    _ ≤ ‖D‖ * ‖(ell (E (u + y))) • y - E (u + y)‖ := D.le_opNorm _
    _ ≤ ‖D‖ * (‖(ell (E (u + y))) • y‖ + ‖E (u + y)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _ = ‖D‖ * (‖ell (E (u + y))‖ * ‖y‖ + ‖E (u + y)‖) := by rw [norm_smul]
    _ ≤ ‖D‖ * ((‖E‖ * (1 + ‖y‖)) * ‖y‖ + ‖E‖ * (1 + ‖y‖)) := by gcongr
    _ = _ := by ring

theorem correctionMap_sub_identity (D E : F →L[ℂ] F)
    (ell : F →L[ℂ] ℂ) (u x y : F) :
    correctionMap D E ell u x - correctionMap D E ell u y =
      D ((ell (E (u + x))) • (x - y) + (ell (E (x - y))) • y - E (x - y)) := by
  have he : E (u + x) - E (u + y) = E (x - y) := by
    rw [map_add, map_add, map_sub]
    abel
  have hl : ell (E (u + x)) - ell (E (u + y)) = ell (E (x - y)) := by
    rw [← map_sub, he]
  unfold correctionMap
  rw [← map_sub]
  congr 1
  rw [← hl, sub_smul, smul_sub, ← he]
  abel

theorem correctionMap_lipschitz_bound (D E : F →L[ℂ] F)
    (ell : F →L[ℂ] ℂ) (hell : ‖ell‖ ≤ 1) (u : F) (hu : ‖u‖ ≤ 1) (x y : F) :
    ‖correctionMap D E ell u x - correctionMap D E ell u y‖ ≤
      ‖D‖ * ‖E‖ * (2 + ‖x‖ + ‖y‖) * ‖x - y‖ := by
  have hex : ‖ell (E (u + x))‖ ≤ ‖E‖ * (1 + ‖x‖) := by
    calc
      _ ≤ ‖ell‖ * ‖E (u + x)‖ := ell.le_opNorm _
      _ ≤ 1 * (‖E‖ * (‖u‖ + ‖x‖)) := by
        gcongr
        exact (E.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _))
      _ ≤ ‖E‖ * (1 + ‖x‖) := by simp only [one_mul]; gcongr
  have hexy : ‖E (x - y)‖ ≤ ‖E‖ * ‖x - y‖ := E.le_opNorm _
  have helxy : ‖ell (E (x - y))‖ ≤ ‖E‖ * ‖x - y‖ := by
    calc
      _ ≤ ‖ell‖ * ‖E (x - y)‖ := ell.le_opNorm _
      _ ≤ 1 * (‖E‖ * ‖x - y‖) := by gcongr
      _ = _ := one_mul _
  rw [correctionMap_sub_identity]
  calc
    _ ≤ ‖D‖ * ‖(ell (E (u + x))) • (x - y) + (ell (E (x - y))) • y - E (x - y)‖ := D.le_opNorm _
    _ ≤ ‖D‖ * (‖(ell (E (u + x))) • (x - y) + (ell (E (x - y))) • y‖ + ‖E (x - y)‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ ‖D‖ * ((‖(ell (E (u + x))) • (x - y)‖ + ‖(ell (E (x - y))) • y‖) + ‖E (x - y)‖) := by
      gcongr
      exact norm_add_le _ _
    _ = ‖D‖ * ((‖ell (E (u + x))‖ * ‖x - y‖ + ‖ell (E (x - y))‖ * ‖y‖) + ‖E (x - y)‖) := by simp only [norm_smul]
    _ ≤ ‖D‖ * (((‖E‖ * (1 + ‖x‖)) * ‖x - y‖ + (‖E‖ * ‖x - y‖) * ‖y‖) + ‖E‖ * ‖x - y‖) := by gcongr
    _ = _ := by ring

theorem correctionMap_maps_closedBall (D E : F →L[ℂ] F)
    (ell : F →L[ℂ] ℂ) (hell : ‖ell‖ ≤ 1) (u : F) (hu : ‖u‖ ≤ 1)
    (hsmall : ‖D‖ * ‖E‖ ≤ 1 / 16) :
    Set.MapsTo (correctionMap D E ell u)
      (Metric.closedBall 0 (2 * (‖D‖ * ‖E‖)))
      (Metric.closedBall 0 (2 * (‖D‖ * ‖E‖))) := by
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right] at hy ⊢
  have ha : 0 ≤ ‖D‖ * ‖E‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hy8 : ‖y‖ ≤ 1 / 8 := by linarith
  have hsq : (1 + ‖y‖) ^ 2 ≤ 2 := by nlinarith [norm_nonneg y]
  exact (correctionMap_norm_bound D E ell hell u hu y).trans
    (by nlinarith)

theorem correctionMap_contracts_closedBall (D E : F →L[ℂ] F)
    (ell : F →L[ℂ] ℂ) (hell : ‖ell‖ ≤ 1) (u : F) (hu : ‖u‖ ≤ 1)
    (hsmall : ‖D‖ * ‖E‖ ≤ 1 / 16) :
    ContractingWith (1 / 4 : ℝ≥0)
      ((correctionMap_maps_closedBall D E ell hell u hu hsmall).restrict
        (correctionMap D E ell u) _ _) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  simp only [Subtype.dist_eq, dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  change ‖correctionMap D E ell u x.val - correctionMap D E ell u y.val‖ ≤
    (1 / 4 : ℝ) * ‖x.val - y.val‖
  have hx : ‖x.val‖ ≤ 1 / 8 := by
    have ht := x.property
    rw [Metric.mem_closedBall, dist_zero_right] at ht
    linarith
  have hy : ‖y.val‖ ≤ 1 / 8 := by
    have ht := y.property
    rw [Metric.mem_closedBall, dist_zero_right] at ht
    linarith
  have hcoef : ‖D‖ * ‖E‖ * (2 + ‖x.val‖ + ‖y.val‖) ≤ 1 / 4 := by
    have ha : 0 ≤ ‖D‖ * ‖E‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    nlinarith [norm_nonneg x.val, norm_nonneg y.val]
  exact (correctionMap_lipschitz_bound D E ell hell u hu x.val y.val).trans
    (mul_le_mul_of_nonneg_right hcoef (norm_nonneg _))

/-- The correction exists in the stated ball, including zero perturbation. -/
theorem exists_correction_fixedPoint [CompleteSpace F] (D E : F →L[ℂ] F)
    (ell : F →L[ℂ] ℂ) (hell : ‖ell‖ ≤ 1) (u : F) (hu : ‖u‖ ≤ 1)
    (hsmall : ‖D‖ * ‖E‖ ≤ 1 / 16) :
    ∃ y : F, ‖y‖ ≤ 2 * (‖D‖ * ‖E‖) ∧ correctionMap D E ell u y = y := by
  have hm := correctionMap_maps_closedBall D E ell hell u hu hsmall
  have hc := correctionMap_contracts_closedBall D E ell hell u hu hsmall
  have hzero : (0 : F) ∈ Metric.closedBall 0 (2 * (‖D‖ * ‖E‖)) := by
    rw [Metric.mem_closedBall, dist_self]
    positivity
  obtain ⟨y, hy, hfix, _⟩ := hc.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hm hzero
    (edist_ne_top (0 : F) _)
  refine ⟨y, ?_, hfix⟩
  simpa only [Metric.mem_closedBall, dist_zero_right] using hy

end SchurFormal.EigenvectorFixedPoint
