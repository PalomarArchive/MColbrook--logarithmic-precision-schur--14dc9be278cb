module
public import Schur.NativeSchedulePrecision
public section
namespace SchurFormal.NativeSchedule
open NativeControl ControlGrowth ExplicitSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def maximumFourteen (f : Fin 14 → ℝ) : ℝ := max (f 0) (max (f 1) (max (f 2) (max (f 3) (max (f 4) (max (f 5) (max (f 6) (max (f 7) (max (f 8) (max (f 9) (max (f 10) (max (f 11) (max (f 12) (f 13)))))))))))))
@[expose] def maximumExprFourteen (f : Fin 14 → FractionExpr) : FractionExpr := FractionExpr.maximum (f 0) (FractionExpr.maximum (f 1) (FractionExpr.maximum (f 2) (FractionExpr.maximum (f 3) (FractionExpr.maximum (f 4) (FractionExpr.maximum (f 5) (FractionExpr.maximum (f 6) (FractionExpr.maximum (f 7) (FractionExpr.maximum (f 8) (FractionExpr.maximum (f 9) (FractionExpr.maximum (f 10) (FractionExpr.maximum (f 11) (FractionExpr.maximum (f 12) (f 13)))))))))))))

theorem le_maximumFourteen (f : Fin 14 → ℝ) (i : Fin 14) :
    f i ≤ maximumFourteen f := by
  fin_cases i <;> simp [maximumFourteen,le_max_iff]

theorem maximumFourteen_le (f : Fin 14 → ℝ) (x : ℝ) (h : ∀ i, f i ≤ x) :
    maximumFourteen f ≤ x := max_le (h 0) (max_le (h 1) (max_le (h 2) (max_le (h 3) (max_le (h 4) (max_le (h 5) (max_le (h 6) (max_le (h 7) (max_le (h 8) (max_le (h 9) (max_le (h 10) (max_le (h 11) (max_le (h 12) (h 13)))))))))))))

theorem maximumFourteen_magnitude (p : Parameters) :
    maximumFourteen (magnitudeRow p) = magnitudeBase p := by
  classical
  apply le_antisymm
  · exact maximumFourteen_le _ _ (magnitudeRow_le_base p)
  · have hm := Finset.max'_mem (magnitudeSet p) (magnitudeSet_nonempty p)
    obtain ⟨i,_,heq⟩ := Finset.mem_image.mp hm
    change magnitudeRow p i = magnitudeBase p at heq
    rw [← heq]
    exact le_maximumFourteen _ i

theorem maximumExprFourteen_correct (f : Fin 14 → FractionExpr)
    (g : ℕ → ℕ → ℕ → Fin 14 → ℝ)
    (h : ∀ i, Realises (f i) (fun n kd kp => g n kd kp i)) :
    Realises (maximumExprFourteen f) (fun n kd kp => maximumFourteen (g n kd kp)) :=
  realises_max (h 0) (realises_max (h 1) (realises_max (h 2) (realises_max (h 3) (realises_max (h 4) (realises_max (h 5) (realises_max (h 6) (realises_max (h 7) (realises_max (h 8) (realises_max (h 9) (realises_max (h 10) (realises_max (h 11) (realises_max (h 12) (h 13)))))))))))))

@[expose] def magnitudeExpr (i : Fin 14) : FractionExpr :=
  match i.val with
  | 0 => .literal (2^40)
  | 1 => .power (.literal (2^20)) 100
  | 2 => orderFraction
  | 3 => blockConditionExpr
  | 4 => signBoundExpr
  | 5 => gaussianExpr
  | 6 => .inv nuExpr
  | 7 => .inv marginExpr
  | 8 => .inv rangeExpr
  | 9 => .inv zetaExpr
  | 10 => .inv tauExpr
  | 11 => .inv localErrorExpr
  | 12 => .natural roundsExpr
  | _ => .natural seriesExpr

@[expose] def magnitudeBaseExpr : FractionExpr := maximumExprFourteen magnitudeExpr
@[expose] def magnitudeExponentExpr : Expr := FractionExpr.rootExponent magnitudeBaseExpr 1

theorem magnitude_correct (i : Fin 14) :
    Realises (magnitudeExpr i) (fun n kd kp => magnitudeRow (requestParameters n kd kp) i) := by
  fin_cases i
  · exact twoPower_correct 40
  · exact realises_power (twoPower_correct 20) 100
  · exact orderFraction_correct
  · exact blockCondition_correct
  · exact signBound_correct
  · exact gaussian_correct
  · exact realises_inv nu_correct (fun n kd kp hv => (valid_parameters_domain n kd kp hv).nu_positive)
  · apply realises_inv margin_correct
    intro n kd kp hv
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr hv.1
    have hb := beta_positive n kd kp
    have hh : 0 < dyadicValue (requestParameters n kd kp).H := by unfold dyadicValue; positivity
    change 0 < 8*dyadicValue (requestParameters n kd kp).H*(requestParameters n kd kp).beta/(8*(n : ℝ))
    positivity
  · exact realises_inv range_correct (fun _ _ _ _ => dyadicRootDown_pos _ _)
  · exact realises_inv zeta_correct (fun n kd kp hv => (valid_parameters_domain n kd kp hv).sampling_positive)
  · exact realises_inv tau_correct (fun n kd kp hv => (valid_parameters_domain n kd kp hv).projector_positive)
  · exact realises_inv localError_correct (fun n kd kp hv => (valid_parameters_domain n kd kp hv).local_positive)
  · exact realises_natural rounds_correct
  · exact realises_natural series_correct

theorem magnitudeBase_correct :
    Realises magnitudeBaseExpr (fun n kd kp => magnitudeBase (requestParameters n kd kp)) := by
  have h := maximumExprFourteen_correct magnitudeExpr
    (fun n kd kp => magnitudeRow (requestParameters n kd kp)) magnitude_correct
  intro n kd kp hv
  simpa only [magnitudeBaseExpr,maximumFourteen_magnitude] using h n kd kp hv

theorem magnitudeExponent_correct :
    CountRealises magnitudeExponentExpr (fun n kd kp => magnitudeExponent (requestParameters n kd kp)) :=
  count_log magnitudeBase_correct (fun _ _ _ _ => magnitudeBase_positive _)

end SchurFormal.NativeSchedule
