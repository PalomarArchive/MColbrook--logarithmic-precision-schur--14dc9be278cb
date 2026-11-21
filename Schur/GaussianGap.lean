module
public import Schur.GaussianInverseMajorant
public import Schur.GaussianDetectionMass
public import Schur.GaussianPairLabels
public import Schur.GaussianProperNonsingular
public import Schur.GapDiskNetCover
public import Schur.RobustEigenbasis

/-! A C16 conditioned gap tail for the actual proper Gaussian perturbation.
This uses a finite disk net and measurable inverse-target masses. -/

public section
namespace SchurFormal.Gaussian
open MeasureTheory SchurFormal.MatrixNewton
open scoped ENNReal Matrix.Norms.L2Operator
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

@[expose] def HasSmallLeftFrame {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (eps : ℝ) : Prop :=
  ∃ U : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
    ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M).adjoint.comp
      U.toContinuousLinearMap‖ ≤ eps

@[expose] def HasConditionedClosePair {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (t r : ℝ) : Prop :=
  ∃ (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (i j : Fin n),
    i ≠ j ∧ M = similarDiagonal V lam ∧
    spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ t ∧
    ‖lam i - lam j‖ ≤ r

theorem similarDiagonal_label_norm_le {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (i : Fin n) :
    ‖lam i‖ ≤ spectralNorm (similarDiagonal V lam) := by
  let : Nonempty (Fin n) := ⟨i⟩
  have h := spectrum.norm_le_norm_of_mem
    (SchurFormal.EigenvectorConstruction.similarDiagonal_eigenvalue_mem_spectrum V lam i)
  simpa only [spectralNorm_eq_l2_opNorm] using h

theorem properGaussian_shift_left_frame_tail {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma eps : ℝ)
    (hsigma : sigma ≠ 0) (heps : 0 < eps) (z : ℂ) :
    (Measure.pi (fun _ : Fin n => properVectorGaussian n))
      {rows | HasSmallLeftFrame (matrixFromRows A sigma rows - z • 1) eps} ≤
      ENNReal.ofReal (16 * (n : ℝ) ^ 4 * eps ^ 8 / sigma ^ 8) := by
  let mu := Measure.pi (fun _ : Fin n => properVectorGaussian n)
  let N : Set (Fin n → EuclideanSpace ℂ (Fin n)) :=
    {rows | ¬ IsUnit (matrixFromRows A sigma rows - z • 1)}
  let T : Set (Fin n → EuclideanSpace ℂ (Fin n)) :=
    {rows | ENNReal.ofReal (1 / 384 : ℝ) ≤
      inverseTargetMass (matrixFromRows (A - z • 1) sigma rows) eps}
  have hnull : mu N = 0 := by
    exact (ae_iff.mp (properGaussianRows_shift_unit_ae A sigma hsigma z))
  have hshift (rows : Fin n → EuclideanSpace ℂ (Fin n)) :
      matrixFromRows (A - z • 1) sigma rows =
        matrixFromRows A sigma rows - z • 1 := by
    ext i j
    simp [matrixFromRows]
    ring
  have hsub : {rows | HasSmallLeftFrame (matrixFromRows A sigma rows - z • 1) eps} ⊆
      N ∪ T := by
    intro rows hrows
    by_cases hunit : IsUnit (matrixFromRows A sigma rows - z • 1)
    · apply Or.inr
      obtain ⟨U, hU⟩ := hrows
      change ENNReal.ofReal (1 / 384 : ℝ) ≤
        inverseTargetMass (matrixFromRows (A - z • 1) sigma rows) eps
      rw [hshift]
      exact inverseTargetMass_lower_of_left_frame _ hunit U eps heps hU
    · exact Or.inl hunit
  calc
    _ ≤ mu (N ∪ T) := measure_mono hsub
    _ ≤ mu N + mu T := measure_union_le _ _
    _ = mu T := by rw [hnull, zero_add]
    _ ≤ _ := inverseTargetMass_tail (A - z • 1) sigma eps hsigma heps.le

theorem conditioned_close_pair_net_frame {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (t r : ℝ)
    (hr : 0 < r) (hr1 : r ≤ 1) (hnorm : spectralNorm M ≤ 2)
    (hpair : HasConditionedClosePair M t r) :
    ∃ z ∈ gapDiskNet r, HasSmallLeftFrame (M - z • 1) (t * r) := by
  obtain ⟨V, lam, i, j, hij, hM, hcond, hclose⟩ := hpair
  have hni : ‖lam i‖ ≤ 2 := by
    rw [hM] at hnorm
    exact (similarDiagonal_label_norm_le V lam i).trans hnorm
  have hnj : ‖lam j‖ ≤ 2 := by
    rw [hM] at hnorm
    exact (similarDiagonal_label_norm_le V lam j).trans hnorm
  obtain ⟨z, hz, hi, hj⟩ := gapDiskNet_pair_cover r hr hr1 (lam i) (lam j) hni hnj hclose
  refine ⟨z, hz, ?_⟩
  rw [hM]
  exact close_eigenpair_left_frame V lam i j hij z r t hr.le hi hj hcond

theorem properGaussian_conditioned_gap_tail {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma t r : ℝ)
    (hsigma : sigma ≠ 0) (ht : 0 < t) (hr : 0 < r) (hr1 : r ≤ 1) :
    (Measure.pi (fun _ : Fin n => properVectorGaussian n))
      {rows | spectralNorm (matrixFromRows A sigma rows) ≤ 2 ∧
        HasConditionedClosePair (matrixFromRows A sigma rows) t r} ≤
      ENNReal.ofReal (2304 * (n : ℝ) ^ 4 * t ^ 8 * r ^ 6 / sigma ^ 8) := by
  classical
  let mu := Measure.pi (fun _ : Fin n => properVectorGaussian n)
  let E : ℂ → Set (Fin n → EuclideanSpace ℂ (Fin n)) :=
    fun z => {rows | HasSmallLeftFrame (matrixFromRows A sigma rows - z • 1) (t * r)}
  have hsub : {rows | spectralNorm (matrixFromRows A sigma rows) ≤ 2 ∧
      HasConditionedClosePair (matrixFromRows A sigma rows) t r} ⊆
      ⋃ z ∈ gapDiskNet r, E z := by
    intro rows hrows
    obtain ⟨z, hz, hf⟩ := conditioned_close_pair_net_frame _ t r hr hr1 hrows.1 hrows.2
    exact Set.mem_iUnion.mpr ⟨z, Set.mem_iUnion.mpr ⟨hz, hf⟩⟩
  let b : ℝ := 16 * (n : ℝ) ^ 4 * (t * r) ^ 8 / sigma ^ 8
  have hb : 0 ≤ b := by dsimp [b]; positivity
  calc
    _ ≤ mu (⋃ z ∈ gapDiskNet r, E z) := measure_mono hsub
    _ ≤ ∑ z ∈ gapDiskNet r, mu (E z) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _z ∈ gapDiskNet r, ENNReal.ofReal b := by
      apply Finset.sum_le_sum
      intro z hz
      exact properGaussian_shift_left_frame_tail A sigma (t * r) hsigma (mul_pos ht hr) z
    _ = ENNReal.ofReal (((gapDiskNet r).card : ℝ) * b) := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hb)]
      simp
    _ ≤ ENNReal.ofReal ((144 / r ^ 2) * b) :=
      ENNReal.ofReal_mono (mul_le_mul_of_nonneg_right (gapDiskNet_card r hr hr1) hb)
    _ = _ := by
      congr 1
      dsimp [b]
      field_simp [hr.ne', hsigma]
      ring

theorem normalized_properGaussian_conditioned_gap_tail {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (gamma t r : ℝ)
    (hgamma : 0 < gamma) (ht : 0 < t) (hr : 0 < r) (hr1 : r ≤ 1) :
    (Measure.pi (fun _ : Fin n => properVectorGaussian n))
      {rows | spectralNorm (matrixFromRows A (gamma / Real.sqrt (n : ℝ)) rows) ≤ 2 ∧
        HasConditionedClosePair (matrixFromRows A (gamma / Real.sqrt (n : ℝ)) rows) t r} ≤
      ENNReal.ofReal (2304 * (n : ℝ) ^ 8 * t ^ 8 * r ^ 6 / gamma ^ 8) := by
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hnR
  have htail := properGaussian_conditioned_gap_tail A (gamma / Real.sqrt (n : ℝ))
    t r (ne_of_gt (div_pos hgamma hsqrt)) ht hr hr1
  have hs8 : Real.sqrt (n : ℝ) ^ 8 = (n : ℝ) ^ 4 := by
    calc
      _ = (Real.sqrt (n : ℝ) ^ 2) ^ 4 := by ring
      _ = _ := by rw [Real.sq_sqrt hnR.le]
  convert htail using 1
  congr 1
  rw [div_pow, hs8]
  field_simp

#print axioms similarDiagonal_label_norm_le
#print axioms properGaussian_shift_left_frame_tail
#print axioms conditioned_close_pair_net_frame
#print axioms properGaussian_conditioned_gap_tail
#print axioms normalized_properGaussian_conditioned_gap_tail
end SchurFormal.Gaussian
