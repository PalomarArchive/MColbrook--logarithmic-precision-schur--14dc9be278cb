module
public import Schur.GaussianUnitMatrix
public import Schur.GaussianTargetDetection
public section
namespace SchurFormal.Gaussian
open MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def inverseTargetEvent {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (eps : ℝ) :
    Set (Fin 2 → EuclideanSpace ℂ (Fin n)) :=
  {cols | ∀ v : DetectorSpace, Real.sqrt 2 * ‖v‖ ≤
    eps * ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M⁻¹ (twoTargetImage cols v)‖}

theorem matrixInverse_measurable (n : ℕ) :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℂ => M⁻¹) := by
  classical
  simp only [Matrix.inv_def, Ring.inverse_eq_inv]
  fun_prop

@[expose] def matrixTargetAction {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ)
    (cols : Fin 2 → EuclideanSpace ℂ (Fin n)) (v : DetectorSpace) :
    EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun i => ∑ j, M i j * (twoTargetImage cols v).ofLp j)

theorem matrixTargetAction_eq {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ)
    (cols : Fin 2 → EuclideanSpace ℂ (Fin n)) (v : DetectorSpace) :
    matrixTargetAction M cols v = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M (twoTargetImage cols v) := by
  apply WithLp.ofLp_injective
  rw [Matrix.ofLp_toEuclideanCLM]
  rfl

theorem inverseTargetConorm_closed (n : ℕ) (eps : ℝ) :
    IsClosed {pair : Matrix (Fin n) (Fin n) ℂ ×
      (Fin 2 → EuclideanSpace ℂ (Fin n)) |
        ∀ v : DetectorSpace, Real.sqrt 2 * ‖v‖ ≤
          eps * ‖matrixTargetAction pair.1 pair.2 v‖} := by
  have heq : {pair : Matrix (Fin n) (Fin n) ℂ ×
      (Fin 2 → EuclideanSpace ℂ (Fin n)) |
        ∀ v : DetectorSpace, Real.sqrt 2 * ‖v‖ ≤
          eps * ‖matrixTargetAction pair.1 pair.2 v‖} =
      ⋂ v : DetectorSpace, {pair |
        Real.sqrt 2 * ‖v‖ ≤ eps * ‖matrixTargetAction pair.1 pair.2 v‖} := by
    ext pair
    simp
  rw [heq]
  apply isClosed_iInter
  intro v
  exact isClosed_le continuous_const (by
    unfold matrixTargetAction twoTargetImage
    fun_prop)

theorem inverseTargetEvent_joint_measurable (n : ℕ) (eps : ℝ) :
    MeasurableSet {pair : Matrix (Fin n) (Fin n) ℂ ×
      (Fin 2 → EuclideanSpace ℂ (Fin n)) |
        pair.2 ∈ inverseTargetEvent pair.1 eps} := by
  have hf : Measurable (fun pair : Matrix (Fin n) (Fin n) ℂ ×
      (Fin 2 → EuclideanSpace ℂ (Fin n)) => (pair.1⁻¹,pair.2)) :=
    ((matrixInverse_measurable n).comp measurable_fst).prodMk measurable_snd
  have hh := (inverseTargetConorm_closed n eps).measurableSet.preimage hf
  simpa only [Set.preimage_setOf_eq,matrixTargetAction_eq,inverseTargetEvent,Set.mem_setOf_eq] using hh

theorem inverseTargetEvent_measurable {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (eps : ℝ) :
    MeasurableSet (inverseTargetEvent M eps) := by
  have hf : Measurable (fun cols : Fin 2 → EuclideanSpace ℂ (Fin n) => (M,cols)) :=
    measurable_const.prodMk measurable_id
  have hh := (inverseTargetEvent_joint_measurable n eps).preimage hf
  simpa only [Set.preimage_setOf_eq,inverseTargetEvent,Set.mem_setOf_eq] using hh

theorem inverseTargetEvent_isUnit {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (eps : ℝ)
    (cols : Fin 2 → EuclideanSpace ℂ (Fin n))
    (hcols : cols ∈ inverseTargetEvent M eps) : IsUnit M := by
  classical
  by_contra hM
  have hinv : M⁻¹ = 0 :=
    M.nonsing_inv_apply_not_isUnit (fun hd => hM (M.isUnit_iff_isUnit_det.mpr hd))
  have h := hcols (EuclideanSpace.single (0 : Fin 2) (1 : ℂ))
  simp only [hinv, map_zero, ContinuousLinearMap.zero_apply, norm_zero, mul_zero] at h
  have hnorm : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℂ)‖ = 1 := by simp
  rw [hnorm,mul_one] at h
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

theorem inverseTargetEvent_witness {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (eps : ℝ)
    (cols : Fin 2 → EuclideanSpace ℂ (Fin n))
    (hcols : cols ∈ inverseTargetEvent M eps) :
    ∃ E : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n),
      E.toContinuousLinearMap = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) M ∧
      ∀ v : DetectorSpace, Real.sqrt 2 * ‖v‖ ≤ eps * ‖E.symm (twoTargetImage cols v)‖ := by
  obtain ⟨V,hV⟩ := inverseTargetEvent_isUnit M eps cols hcols
  refine ⟨matrixUnitEuclideanEquiv V,?_,?_⟩
  · rw [matrixUnitEuclideanEquiv_toCLM,hV]
  · intro v
    change Real.sqrt 2 * ‖v‖ ≤ eps * ‖(matrixUnitEuclideanEquiv V).symm.toContinuousLinearMap
      (twoTargetImage cols v)‖
    rw [matrixUnitEuclideanEquiv_symm_toCLM,hV]
    exact hcols v

end SchurFormal.Gaussian
