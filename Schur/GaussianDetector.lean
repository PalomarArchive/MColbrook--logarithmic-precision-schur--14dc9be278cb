module

public import Schur.GaussianDetectorBoxes
public import Schur.GaussianDetectorCoordinates
public import Schur.GaussianDetectionConstant

public section
namespace SchurFormal.Gaussian
open MeasureTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def detectorPairEvent : Set (DetectorSpace × DetectorSpace) :=
  {p | ∀ v : DetectorSpace,
    Real.sqrt 2 * ‖v‖ ≤ ‖v.ofLp 0 • p.1 + v.ofLp 1 • p.2‖}

theorem detectorPairEvent_measurable : MeasurableSet detectorPairEvent := by
  have heq : detectorPairEvent =
      ⋂ v : DetectorSpace, {p : DetectorSpace × DetectorSpace |
        Real.sqrt 2 * ‖v‖ ≤ ‖v.ofLp 0 • p.1 + v.ofLp 1 • p.2‖} := by
    ext p
    simp [detectorPairEvent]
  rw [heq]
  exact (isClosed_iInter (fun v => isClosed_le continuous_const (by fun_prop))).measurableSet

theorem detector_first_vector_probability :
    ENNReal.ofReal (Real.exp (-3) * (4 - 3 * Real.exp (-1))) ≤
      properVectorGaussian 2 {x | (3 : ℝ) ≤ ‖x‖ ^ 2} := by
  let S : Set (ℂ × ℂ) := {z | 3 ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2}
  have hs : detectorPairEquiv ⁻¹' S = {x : DetectorSpace | (3 : ℝ) ≤ ‖x‖ ^ 2} := by
    ext x
    simp [S, detectorPairEquiv_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  calc
    _ ≤ ((complexGaussian 0 1).prod (complexGaussian 0 1)) S :=
      detector_first_column_probability
    _ = properVectorGaussian 2 {x | (3 : ℝ) ≤ ‖x‖ ^ 2} := by
      rw [← properVectorGaussian_pair_law, MeasurableEquiv.map_apply, hs]

theorem detector_fibre_probability (x : DetectorSpace) (hx : (3 : ℝ) ≤ ‖x‖ ^ 2) :
    ENNReal.ofReal (Real.exp (-3) * (1 - Real.exp (-(1 / 2 : ℝ)))) ≤
      properVectorGaussian 2 {y | (x, y) ∈ detectorPairEvent} := by
  have hxne : x ≠ 0 := by
    intro h
    rw [h] at hx
    norm_num at hx
  obtain ⟨U, hU0, hU1⟩ := detector_frame_exists x hxne
  have hsub : {y : DetectorSpace | U y ∈ detectorSecondEvent} ⊆
      {y | (x, y) ∈ detectorPairEvent} := by
    intro y hy
    change ‖(U y).ofLp 0‖ ^ 2 < (1 / 2 : ℝ) ∧ (3 : ℝ) ≤ ‖(U y).ofLp 1‖ ^ 2 at hy
    change ∀ v : DetectorSpace, _
    intro v
    have hlower := detector_triangular_lower (U x) (U y)
      (by simpa only [U.norm_map] using hx) hU1 hy.1.le hy.2 v
    have hmap : U (v.ofLp 0 • x + v.ofLp 1 • y) =
        v.ofLp 0 • U x + v.ofLp 1 • U y := by simp
    rw [← hmap, U.norm_map] at hlower
    exact hlower
  calc
    _ = properVectorGaussian 2 {y | U y ∈ detectorSecondEvent} :=
      (detectorSecondEvent_rotated_probability U).symm
    _ ≤ _ := measure_mono hsub

theorem detectorPairEvent_probability :
    ENNReal.ofReal (detectorRectangleProbability) ≤
      ((properVectorGaussian 2).prod (properVectorGaussian 2)) detectorPairEvent := by
  let A : Set DetectorSpace := {x | (3 : ℝ) ≤ ‖x‖ ^ 2}
  let c1 : ℝ := Real.exp (-3) * (4 - 3 * Real.exp (-1))
  let c2 : ℝ := Real.exp (-3) * (1 - Real.exp (-(1 / 2 : ℝ)))
  have hA : MeasurableSet A := measurableSet_le measurable_const (by fun_prop)
  have hc1 : 0 ≤ c1 := by
    dsimp [c1]
    have h := detector_exp_negative_upper.1
    apply mul_nonneg (Real.exp_pos _).le
    linarith
  have halgebra : c1 * c2 = detectorRectangleProbability := by
    dsimp [c1, c2, detectorRectangleProbability]
    have h6 : Real.exp (-6) = Real.exp (-3) * Real.exp (-3) := by
      rw [← Real.exp_add]
      norm_num
    rw [h6]
    ring
  have hind : A.indicator (fun _ => ENNReal.ofReal c2) ≤
      fun x => properVectorGaussian 2 {y | (x, y) ∈ detectorPairEvent} := by
    intro x
    by_cases hx : x ∈ A
    · simpa only [Set.indicator_of_mem hx] using detector_fibre_probability x hx
    · simp [hx]
  have hint : ENNReal.ofReal c2 * properVectorGaussian 2 A ≤
      ((properVectorGaussian 2).prod (properVectorGaussian 2)) detectorPairEvent := by
    calc
      _ = ∫⁻ x, A.indicator (fun _ => ENNReal.ofReal c2) x ∂properVectorGaussian 2 := by
        rw [lintegral_indicator hA, lintegral_const]
        simp
      _ ≤ ∫⁻ x, properVectorGaussian 2 {y | (x, y) ∈ detectorPairEvent}
          ∂properVectorGaussian 2 := lintegral_mono hind
      _ = _ := by
        rw [Measure.prod_apply detectorPairEvent_measurable]
        rfl
  calc
    _ = ENNReal.ofReal c1 * ENNReal.ofReal c2 := by
      rw [← ENNReal.ofReal_mul hc1, halgebra]
    _ = ENNReal.ofReal c2 * ENNReal.ofReal c1 := mul_comm _ _
    _ ≤ ENNReal.ofReal c2 * properVectorGaussian 2 A :=
      by
        gcongr
        exact detector_first_vector_probability
    _ ≤ _ := hint

theorem properGaussian_two_column_detector :
    ENNReal.ofReal (1 / 384 : ℝ) ≤
      (Measure.pi (fun _ : Fin 2 => properVectorGaussian 2))
        {cols | ∀ v : DetectorSpace,
          Real.sqrt 2 * ‖v‖ ≤ ‖∑ j : Fin 2, v.ofLp j • cols j‖} := by
  have law := (measurePreserving_finTwoArrow (properVectorGaussian 2)).map_eq
  have hpre : (MeasurableEquiv.finTwoArrow :
      (Fin 2 → DetectorSpace) → DetectorSpace × DetectorSpace) ⁻¹' detectorPairEvent =
      {cols | ∀ v : DetectorSpace,
        Real.sqrt 2 * ‖v‖ ≤ ‖∑ j : Fin 2, v.ofLp j • cols j‖} := by
    ext cols
    simp [detectorPairEvent, Fin.sum_univ_two]
  calc
    _ ≤ ENNReal.ofReal detectorRectangleProbability :=
      ENNReal.ofReal_mono detector_rectangle_constant.le
    _ ≤ ((properVectorGaussian 2).prod (properVectorGaussian 2)) detectorPairEvent :=
      detectorPairEvent_probability
    _ = ((Measure.pi (fun _ : Fin 2 => properVectorGaussian 2)).map
        MeasurableEquiv.finTwoArrow) detectorPairEvent := by rw [law]
    _ = _ := by rw [MeasurableEquiv.map_apply, hpre]

end SchurFormal.Gaussian
