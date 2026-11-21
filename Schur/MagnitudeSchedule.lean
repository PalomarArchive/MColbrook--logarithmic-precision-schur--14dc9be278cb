module
public import Schur.PrecisionGrowth
public section
namespace SchurFormal.ExplicitSchedule
open SchurFormal.ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def magnitudeRow (q : Parameters) (i : Fin 14) : ℝ :=
  match i.val with
  | 0 => (2 : ℝ)^40
  | 1 => ((2 : ℝ)^20)^100
  | 2 => q.n
  | 3 => q.K
  | 4 => q.B
  | 5 => q.VG
  | 6 => q.nu⁻¹
  | 7 => q.eta⁻¹
  | 8 => q.s⁻¹
  | 9 => q.zeta⁻¹
  | 10 => q.tau⁻¹
  | 11 => q.d⁻¹
  | 12 => q.D
  | _ => q.J

@[expose] noncomputable def magnitudeSet (q : Parameters) : Finset ℝ := by
  classical
  exact Finset.univ.image (magnitudeRow q)

theorem magnitudeSet_nonempty (q : Parameters) : (magnitudeSet q).Nonempty := by
  classical
  exact Finset.univ_nonempty.image (magnitudeRow q)

@[expose] noncomputable def magnitudeBase (q : Parameters) : ℝ :=
  (magnitudeSet q).max' (magnitudeSet_nonempty q)

theorem magnitudeRow_le_base (q : Parameters) (i : Fin 14) :
    magnitudeRow q i ≤ magnitudeBase q := by
  classical
  exact Finset.le_max' _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩)

theorem magnitudeBase_positive (q : Parameters) : 0 < magnitudeBase q := by
  have h := magnitudeRow_le_base q (0 : Fin 14)
  have h0 : 0 < magnitudeRow q (0 : Fin 14) := by norm_num [magnitudeRow]
  exact h0.trans_le h

@[expose] noncomputable def magnitudeExponent (q : Parameters) : ℕ :=
  Nat.ceil (Real.log (magnitudeBase q)/Real.log 2)

@[expose] noncomputable def magnitudeR (q : Parameters) : ℝ :=
  (2 : ℝ)^magnitudeExponent q

theorem magnitudeR_bounds (q : Parameters) (i : Fin 14) :
    magnitudeRow q i ≤ magnitudeR q :=
  (magnitudeRow_le_base q i).trans (log2Ceil_power_bound _ (magnitudeBase_positive q))

theorem magnitudeR_ge_two (q : Parameters) : (2 : ℝ) ≤ magnitudeR q := by
  have h := magnitudeR_bounds q (0 : Fin 14)
  norm_num [magnitudeRow] at h
  linarith

theorem magnitudeRow_envelope (i : Fin 14) :
    Envelope (fun n kd kp => magnitudeRow (requestParameters n kd kp) i) := by
  fin_cases i
  · exact envelope_const ((2 : ℝ)^40)
  · exact envelope_const (((2 : ℝ)^20)^100)
  · exact envelope_dimension
  · exact blockCondition_envelope
  · exact signBound_envelope
  · exact gaussianCutoff_envelope
  · exact envelope_inv initialError_envelope
  · exact envelope_inv gridMargin_envelope
  · exact envelope_inv rangeThreshold_envelope
  · exact envelope_inv entryError_envelope
  · exact envelope_inv projectorError_envelope
  · exact envelope_inv localError_envelope
  · exact envelope_of_linear subdivisionDepth_linear
  · exact envelope_of_linear samplerSeries_linear

theorem magnitudeBase_envelope :
    Envelope (fun n kd kp => magnitudeBase (requestParameters n kd kp)) := by
  apply envelope_finite_choice
    (fun i n kd kp => magnitudeRow (requestParameters n kd kp) i) _ magnitudeRow_envelope
  intro n kd kp hv
  classical
  have hm := Finset.max'_mem (magnitudeSet (requestParameters n kd kp)) (magnitudeSet_nonempty _)
  obtain ⟨i,hi,heq⟩ := Finset.mem_image.mp hm
  exact ⟨i,heq.symm⟩

theorem magnitudeExponent_linear :
    LinearBound (fun n kd kp => magnitudeExponent (requestParameters n kd kp)) :=
  linear_log2ceil magnitudeBase_envelope.1 (fun n kd kp hv => magnitudeBase_positive _)

theorem magnitudeR_envelope :
    Envelope (fun n kd kp => magnitudeR (requestParameters n kd kp)) := by
  have h := envelope_rootUp magnitudeBase_envelope.1 1 (by norm_num)
    (fun n kd kp hv => magnitudeBase_positive (requestParameters n kd kp))
  simpa only [magnitudeR,magnitudeExponent,dyadicRootUp,Real.logb,Nat.cast_one,div_one] using h

end SchurFormal.ExplicitSchedule
