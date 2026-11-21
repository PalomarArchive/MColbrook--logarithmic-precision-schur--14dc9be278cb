module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Deterministic column-distance cover for a small singular value.
The residual is expressed by explicit coefficients in the other columns,
so the later conditional probability proof needs no varying-subspace premise. -/

public section

namespace SchurFormal

set_option backward.isDefEq.respectTransparency false

theorem unit_vector_large_coordinate {r : ℕ} (hr : 0 < r)
    (v : EuclideanSpace ℂ (Fin r)) (hv : ‖v‖ = 1) :
    ∃ j : Fin r, 1 / Real.sqrt (r : ℝ) ≤ ‖v j‖ := by
  classical
  letI : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin r))
    (fun i => ‖v i‖) Finset.univ_nonempty
  have hsum : (∑ i : Fin r, ‖v i‖ ^ 2) ≤ (r : ℝ) * ‖v j‖ ^ 2 := by
    calc
      _ ≤ ∑ _i : Fin r, ‖v j‖ ^ 2 := Finset.sum_le_sum (fun i hi => by
        have hm := hmax i hi
        nlinarith [norm_nonneg (v i), norm_nonneg (v j)])
      _ = _ := by simp
  have hnorm : (∑ i : Fin r, ‖v i‖ ^ 2) = 1 := by
    have ht := EuclideanSpace.norm_sq_eq v
    simpa only [hv, one_pow] using ht.symm
  have hroot : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hr)
  have hprod0 : 0 ≤ Real.sqrt (r : ℝ) * ‖v j‖ := by positivity
  have hprod2 : 1 ≤ (Real.sqrt (r : ℝ) * ‖v j‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg r)]
    linarith
  have hprod : 1 ≤ Real.sqrt (r : ℝ) * ‖v j‖ := by nlinarith
  refine ⟨j, (div_le_iff₀ hroot).mpr ?_⟩
  nlinarith

theorem inverse_coordinate_bound {r : ℕ} (hr : 0 < r) (z : ℂ)
    (hz : 1 / Real.sqrt (r : ℝ) ≤ ‖z‖) :
    z ≠ 0 ∧ ‖z⁻¹‖ ≤ Real.sqrt (r : ℝ) := by
  have hroot : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hr)
  have hpos : 0 < 1 / Real.sqrt (r : ℝ) := by positivity
  constructor
  · intro he
    rw [he, norm_zero] at hz
    linarith
  · have ht := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 1 by norm_num) hpos hz
    simpa only [one_div, inv_inv, norm_inv] using ht

theorem column_residual_coefficients {r : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] (Y : Fin r → F) (v : Fin r → ℂ)
    (j : Fin r) (hj : v j ≠ 0) :
    ∃ a : Fin r → ℂ,
      Y j - ∑ i ∈ (Finset.univ : Finset (Fin r)).erase j, a i • Y i =
        (v j)⁻¹ • (∑ i : Fin r, v i • Y i) := by
  classical
  let a : Fin r → ℂ := fun i => -((v j)⁻¹ * v i)
  refine ⟨a, ?_⟩
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin r))
    (fun i => v i • Y i) (Finset.mem_univ j)
  rw [← hsplit]
  simp only [smul_add, smul_smul, inv_mul_cancel₀ hj, one_smul, Finset.smul_sum]
  simp only [a, neg_smul, Finset.sum_neg_distrib, sub_neg_eq_add, smul_smul]

/-- A unit vector with a small image forces one column to lie close to a
linear combination of the other columns, with the manuscript's sqrt(r) factor. -/
theorem small_image_column_distance_cover {r : ℕ} (hr : 0 < r) {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] (Y : Fin r → F)
    (v : EuclideanSpace ℂ (Fin r)) (hv : ‖v‖ = 1) (θ : ℝ)
    (hsmall : ‖∑ i : Fin r, v i • Y i‖ < θ) :
    ∃ (j : Fin r) (a : Fin r → ℂ),
      ‖Y j - ∑ i ∈ (Finset.univ : Finset (Fin r)).erase j, a i • Y i‖ <
        Real.sqrt (r : ℝ) * θ := by
  obtain ⟨j, hj⟩ := unit_vector_large_coordinate hr v hv
  obtain ⟨hj0, hjInv⟩ := inverse_coordinate_bound hr (v j) hj
  obtain ⟨a, ha⟩ := column_residual_coefficients Y (fun i => v i) j hj0
  refine ⟨j, a, ?_⟩
  rw [ha, norm_smul]
  calc
    _ ≤ Real.sqrt (r : ℝ) * ‖∑ i : Fin r, v i • Y i‖ :=
      mul_le_mul_of_nonneg_right hjInv (norm_nonneg _)
    _ < _ := mul_lt_mul_of_pos_left hsmall (Real.sqrt_pos.mpr (by exact_mod_cast hr))

end SchurFormal
