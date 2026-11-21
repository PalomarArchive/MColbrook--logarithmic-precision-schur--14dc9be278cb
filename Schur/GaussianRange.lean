module

public import Schur.GaussianProjection
public import Schur.GaussianRows
public import Schur.RangeProjector
public import Schur.RangeColumnCover
public import Schur.RangeNormal

/-! Actual Gaussian small-ball probabilities for the range of an oblique projector.
The probability proof uses a normal vector separately on each fixed fibre. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal InnerProductSpace

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000

@[expose] noncomputable def columnApproximationEvent {n r : ℕ}
    (P : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (sigma : ℝ) (Y : Fin r → EuclideanSpace ℂ (Fin n)) (j : Fin r) (radius : ℝ) :
    Set (EuclideanSpace ℂ (Fin n)) :=
  {x | ∃ a : Fin r → ℂ,
    ‖P ((sigma : ℂ) • x) - ∑ k ∈ (Finset.univ : Finset (Fin r)).erase j, a k • Y k‖ < radius}

theorem isOpen_columnApproximationEvent {n r : ℕ}
    (P : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (sigma : ℝ) (Y : Fin r → EuclideanSpace ℂ (Fin n)) (j : Fin r) (radius : ℝ) :
    IsOpen (columnApproximationEvent P sigma Y j radius) := by
  classical
  have heq : columnApproximationEvent P sigma Y j radius =
      ⋃ a : Fin r → ℂ, {x | ‖P ((sigma : ℂ) • x) -
        ∑ k ∈ (Finset.univ : Finset (Fin r)).erase j, a k • Y k‖ < radius} := by
    ext x
    simp [columnApproximationEvent]
  rw [heq]
  exact isOpen_iUnion (fun _ => isOpen_lt (by fun_prop) continuous_const)

/-- Sharp probability on a fixed other-column fibre. The normal is in range(P),
so its image under the adjoint has norm at least one even for oblique P. -/
theorem columnApproximationEvent_probability {n r : ℕ}
    (P : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (hP : P.comp P = P)
    (sigma : ℝ) (hsigma : 0 < sigma) (Y : Fin r → EuclideanSpace ℂ (Fin n))
    (j : Fin r) (radius : ℝ) (hradius : 0 ≤ radius)
    (q : EuclideanSpace ℂ (Fin n)) (hq : ‖q‖ = 1) (hqr : q ∈ P.range)
    (horth : ∀ k, k ≠ j → inner ℂ q (Y k) = 0) :
    stdGaussian (EuclideanSpace ℂ (Fin n)) (columnApproximationEvent P sigma Y j radius) ≤
      ENNReal.ofReal (radius ^ 2 / (2 * sigma ^ 2)) := by
  classical
  have hu : 1 ≤ ‖P.adjoint q‖ := by
    simpa only [hq] using projector_adjoint_lower_bound_on_range P hP q hqr
  have hsub : columnApproximationEvent P sigma Y j radius ⊆
      {x | ‖(0 : ℂ) + (sigma : ℂ) * inner ℂ (P.adjoint q) x‖ < radius} := by
    intro x hx
    change ∃ a : Fin r → ℂ,
      ‖P ((sigma : ℂ) • x) - ∑ k ∈ (Finset.univ : Finset (Fin r)).erase j, a k • Y k‖ < radius at hx
    obtain ⟨a, ha⟩ := hx
    have hsum : inner ℂ q (∑ k ∈ (Finset.univ : Finset (Fin r)).erase j, a k • Y k) = 0 := by
      rw [inner_sum]
      apply Finset.sum_eq_zero
      intro k hk
      rw [inner_smul_right, horth k (Finset.mem_erase.mp hk).1, mul_zero]
    have hinner : inner ℂ q (P ((sigma : ℂ) • x) -
        ∑ k ∈ (Finset.univ : Finset (Fin r)).erase j, a k • Y k) =
        (sigma : ℂ) * inner ℂ (P.adjoint q) x := by
      rw [inner_sub_right, hsum, sub_zero,
        ← ContinuousLinearMap.adjoint_inner_left P ((sigma : ℂ) • x) q, inner_smul_right]
    have hb := norm_inner_le_norm (𝕜 := ℂ) q
      (P ((sigma : ℂ) • x) - ∑ k ∈ (Finset.univ : Finset (Fin r)).erase j, a k • Y k)
    rw [hq, one_mul] at hb
    have ht := hb.trans_lt ha
    rw [hinner] at ht
    change ‖(0 : ℂ) + (sigma : ℂ) * inner ℂ (P.adjoint q) x‖ < radius
    simpa only [zero_add] using ht
  exact (measure_mono hsub).trans
    (stdGaussian_affine_inner_smallBall_of_one_le_norm (P.adjoint q) hu 0 sigma hsigma radius hradius)

@[expose] noncomputable def projectedColumns {n r : ℕ}
    (P : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (sigma : ℝ)
    (draws : Fin r → EuclideanSpace ℂ (Fin n)) : Fin r → EuclideanSpace ℂ (Fin n) :=
  fun j => P ((sigma : ℂ) • draws j)

@[expose] noncomputable def columnBadEvent {n r : ℕ}
    (P : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (sigma : ℝ) (j : Fin r) (radius : ℝ) : Set (Fin r → EuclideanSpace ℂ (Fin n)) :=
  {draws | ∃ a : Fin r → ℂ,
    ‖projectedColumns P sigma draws j -
      ∑ k ∈ (Finset.univ : Finset (Fin r)).erase j, a k • projectedColumns P sigma draws k‖ < radius}

@[expose] noncomputable def rangeBadEvent {n r : ℕ}
    (P : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (sigma theta : ℝ) : Set (Fin r → EuclideanSpace ℂ (Fin n)) :=
  {draws | ∃ v : EuclideanSpace ℂ (Fin r), ‖v‖ = 1 ∧
    ‖∑ k : Fin r, v k • projectedColumns P sigma draws k‖ < theta}

theorem isOpen_columnBadEvent {n r : ℕ}
    (P : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (sigma : ℝ) (j : Fin r) (radius : ℝ) : IsOpen (columnBadEvent P sigma j radius) := by
  classical
  have heq : columnBadEvent P sigma j radius =
      ⋃ a : Fin r → ℂ, {draws | ‖projectedColumns P sigma draws j -
        ∑ k ∈ (Finset.univ : Finset (Fin r)).erase j, a k • projectedColumns P sigma draws k‖ < radius} := by
    ext draws
    simp [columnBadEvent]
  rw [heq]
  exact isOpen_iUnion (fun _ => isOpen_lt (by unfold projectedColumns; fun_prop) continuous_const)

theorem isOpen_rangeBadEvent {n r : ℕ}
    (P : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))
    (sigma theta : ℝ) : IsOpen (rangeBadEvent (r := r) P sigma theta) := by
  have heq : rangeBadEvent (r := r) P sigma theta =
      ⋃ v : {v : EuclideanSpace ℂ (Fin r) // ‖v‖ = 1},
        {draws | ‖∑ k : Fin r, v.val k • projectedColumns P sigma draws k‖ < theta} := by
    ext draws
    simp [rangeBadEvent]
  rw [heq]
  exact isOpen_iUnion (fun _ => isOpen_lt (by unfold projectedColumns; fun_prop) continuous_const)

theorem rangeBadEvent_subset_column_union {n r : ℕ} (hr : 0 < r)
    (P : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (sigma theta : ℝ) :
    rangeBadEvent (r := r) P sigma theta ⊆
      ⋃ j : Fin r, columnBadEvent P sigma j (Real.sqrt (r : ℝ) * theta) := by
  intro draws hbad
  obtain ⟨v, hv, hsmall⟩ := hbad
  obtain ⟨j, a, ha⟩ := small_image_column_distance_cover hr
    (projectedColumns P sigma draws) v hv theta hsmall
  apply Set.mem_iUnion.mpr
  refine ⟨j, ?_⟩
  change ∃ a : Fin r → ℂ, _
  exact ⟨a, ha⟩

theorem columnBadEvent_probability {n r : ℕ} (hr : 0 < r)
    (P : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (hP : P.comp P = P)
    (hfin : Module.finrank ℂ P.range = r) (sigma : ℝ) (hsigma : 0 < sigma)
    (j : Fin r) (radius : ℝ) (hradius : 0 ≤ radius) :
    (Measure.pi (fun _ : Fin r => stdGaussian (EuclideanSpace ℂ (Fin n))))
      (columnBadEvent P sigma j radius) ≤ ENNReal.ofReal (radius ^ 2 / (2 * sigma ^ 2)) := by
  classical
  let : InnerProductSpace ℂ (EuclideanSpace ℂ (Fin n)) := inferInstance
  apply gaussianProduct_event_le_of_fibres j _ (isOpen_columnBadEvent P sigma j radius).measurableSet
  intro other
  let otherDraws : Fin r → EuclideanSpace ℂ (Fin n) :=
    fun k => if hk : k = j then 0 else other ⟨k, hk⟩
  let Y : Fin r → EuclideanSpace ℂ (Fin n) := projectedColumns P sigma otherDraws
  let Yr : Fin r → P.range :=
    fun k => ⟨Y k, ⟨(sigma : ℂ) • otherDraws k, rfl⟩⟩
  obtain ⟨q, hq, horth⟩ := exists_unit_normal_to_other_columns (F := P.range) hr hfin Yr j
  have horth' : ∀ k, k ≠ j → inner ℂ (q : EuclideanSpace ℂ (Fin n)) (Y k) = 0 := by
    intro k hk
    exact horth k hk
  have hp := columnApproximationEvent_probability P hP sigma hsigma Y j radius hradius
    (q : EuclideanSpace ℂ (Fin n)) hq q.property horth'
  have hsub : {x | assembleRows j (other, x) ∈ columnBadEvent P sigma j radius} ⊆
      columnApproximationEvent P sigma Y j radius := by
    intro x hx
    change ∃ a : Fin r → ℂ,
      ‖projectedColumns P sigma (assembleRows j (other, x)) j -
        ∑ k ∈ (Finset.univ : Finset (Fin r)).erase j,
          a k • projectedColumns P sigma (assembleRows j (other, x)) k‖ < radius at hx
    obtain ⟨a, ha⟩ := hx
    have hactive : projectedColumns P sigma (assembleRows j (other, x)) j = P ((sigma : ℂ) • x) := by
      simp [projectedColumns, assembleRows]
    have hsum : (∑ k ∈ (Finset.univ : Finset (Fin r)).erase j,
        a k • projectedColumns P sigma (assembleRows j (other, x)) k) =
        ∑ k ∈ (Finset.univ : Finset (Fin r)).erase j, a k • Y k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      simp [Y, projectedColumns, assembleRows, otherDraws, hkj]
    change ∃ a : Fin r → ℂ,
      ‖P ((sigma : ℂ) • x) - ∑ k ∈ (Finset.univ : Finset (Fin r)).erase j, a k • Y k‖ < radius
    exact ⟨a, by simpa only [hactive, hsum] using ha⟩
  exact (measure_mono hsub).trans hp

/-- Full range small-ball estimate, proved from the actual iid Gaussian law. -/
theorem rangeBadEvent_probability {n r : ℕ} (hr : 0 < r)
    (P : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (hP : P.comp P = P)
    (hfin : Module.finrank ℂ P.range = r) (sigma : ℝ) (hsigma : 0 < sigma)
    (theta : ℝ) (htheta : 0 < theta) :
    (Measure.pi (fun _ : Fin r => stdGaussian (EuclideanSpace ℂ (Fin n))))
      (rangeBadEvent P sigma theta) ≤ ENNReal.ofReal ((r : ℝ) ^ 2 * theta ^ 2 / (2 * sigma ^ 2)) := by
  classical
  let mu := Measure.pi (fun _ : Fin r => stdGaussian (EuclideanSpace ℂ (Fin n)))
  let radius := Real.sqrt (r : ℝ) * theta
  have hradius : 0 ≤ radius := by dsimp [radius]; positivity
  have hcol (j : Fin r) : mu (columnBadEvent P sigma j radius) ≤
      ENNReal.ofReal (radius ^ 2 / (2 * sigma ^ 2)) :=
    columnBadEvent_probability hr P hP hfin sigma hsigma j radius hradius
  have hreal : (r : ℝ) * (radius ^ 2 / (2 * sigma ^ 2)) =
      (r : ℝ) ^ 2 * theta ^ 2 / (2 * sigma ^ 2) := by
    dsimp [radius]
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
    ring
  calc
    mu (rangeBadEvent P sigma theta) ≤
        mu (⋃ j : Fin r, columnBadEvent P sigma j radius) :=
      measure_mono (rangeBadEvent_subset_column_union hr P sigma theta)
    _ ≤ ∑ j : Fin r, mu (columnBadEvent P sigma j radius) := measure_iUnion_fintype_le mu _
    _ ≤ ∑ _j : Fin r, ENNReal.ofReal (radius ^ 2 / (2 * sigma ^ 2)) :=
      Finset.sum_le_sum (fun j _ => hcol j)
    _ = (r : ℝ≥0∞) * ENNReal.ofReal (radius ^ 2 / (2 * sigma ^ 2)) := by simp [nsmul_eq_mul]
    _ = ENNReal.ofReal ((r : ℝ) * (radius ^ 2 / (2 * sigma ^ 2))) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg r)]
      simp
    _ = _ := congrArg ENNReal.ofReal hreal

/-- The paper's r^2 theta^2 bound for an arbitrary idempotent, at its actual rank. -/
theorem obliqueProjector_range_smallBall {n : ℕ}
    (P : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) (hP : P.comp P = P)
    (hr : 0 < Module.finrank ℂ P.range) (theta : ℝ) (htheta : 0 < theta) :
    (Measure.pi (fun _ : Fin (Module.finrank ℂ P.range) =>
      stdGaussian (EuclideanSpace ℂ (Fin n))))
      (rangeBadEvent P (Real.sqrt 2)⁻¹ theta) ≤
      ENNReal.ofReal ((Module.finrank ℂ P.range : ℝ) ^ 2 * theta ^ 2) := by
  have hsigma : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have h := rangeBadEvent_probability hr P hP rfl (Real.sqrt 2)⁻¹ hsigma theta htheta
  have hvariance : 2 * ((Real.sqrt 2)⁻¹) ^ 2 = (1 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simpa only [hvariance, div_one] using h

#print axioms isOpen_columnApproximationEvent
#print axioms columnApproximationEvent_probability
#print axioms isOpen_columnBadEvent
#print axioms isOpen_rangeBadEvent
#print axioms rangeBadEvent_subset_column_union
#print axioms columnBadEvent_probability
#print axioms rangeBadEvent_probability
#print axioms obliqueProjector_range_smallBall

end SchurFormal.Gaussian
