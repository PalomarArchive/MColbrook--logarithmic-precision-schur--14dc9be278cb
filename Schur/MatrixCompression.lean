module

public import Schur.EigenvectorConstruction
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Principal matrix compression is contractive in the specified spectral
norm, including rectangular coordinate embeddings and empty blocks. -/

public section

open WithLp
open scoped Matrix Matrix.Norms.L2Operator

namespace SchurFormal.MatrixCompression

set_option backward.isDefEq.respectTransparency false

open EigenvectorConstruction

@[expose] def coordinateRestrictionLinear {m n : ℕ} (idx : Fin m ↪ Fin n) :
    EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin m) where
  toFun x := toLp 2 (fun j => x (idx j))
  map_add' := by intro x y; ext j; rfl
  map_smul' := by intro c x; ext j; rfl

theorem coordinateRestrictionLinear_norm_le {m n : ℕ} (idx : Fin m ↪ Fin n)
    (x : EuclideanSpace ℂ (Fin n)) : ‖coordinateRestrictionLinear idx x‖ ≤ ‖x‖ := by
  have hs : ‖coordinateRestrictionLinear idx x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    change (∑ j : Fin m, ‖x (idx j)‖ ^ 2) ≤ ∑ i : Fin n, ‖x i‖ ^ 2
    calc
      _ = ∑ i ∈ (Finset.univ : Finset (Fin m)).map idx, ‖x i‖ ^ 2 := by rw [Finset.sum_map]
      _ ≤ ∑ i : Fin n, ‖x i‖ ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun i _ _ => sq_nonneg _)
  nlinarith [norm_nonneg (coordinateRestrictionLinear idx x), norm_nonneg x]

@[expose] noncomputable def coordinateRestriction {m n : ℕ} (idx : Fin m ↪ Fin n) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  (coordinateRestrictionLinear idx).mkContinuous 1
    (by intro x; simpa only [one_mul] using coordinateRestrictionLinear_norm_le idx x)

theorem coordinateRestriction_apply {m n : ℕ} (idx : Fin m ↪ Fin n)
    (x : EuclideanSpace ℂ (Fin n)) (j : Fin m) : coordinateRestriction idx x j = x (idx j) := rfl

theorem coordinateRestriction_norm_le_one {m n : ℕ} (idx : Fin m ↪ Fin n) :
    ‖coordinateRestriction idx‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖coordinateRestrictionLinear idx x‖ ≤ 1 * ‖x‖
  simpa only [one_mul] using coordinateRestrictionLinear_norm_le idx x

theorem coordinateRestriction_adjoint_coordinate {m n : ℕ} (idx : Fin m ↪ Fin n) (j : Fin m) :
    (coordinateRestriction idx).adjoint (coordinateVector j) = coordinateVector (idx j) := by
  apply ext_inner_right ℂ
  intro x
  rw [ContinuousLinearMap.adjoint_inner_left, coordinateVector_inner, coordinateVector_inner,
    coordinateRestriction_apply]

theorem euclidean_sum_apply {m n : ℕ} (v : Fin m → EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    (∑ j : Fin m, v j) i = ∑ j : Fin m, v j i := by
  rw [← coordinateVector_inner i (∑ j : Fin m, v j), inner_sum]
  simp only [coordinateVector_inner]

theorem euclidean_coordinate_sum {m : ℕ} (x : EuclideanSpace ℂ (Fin m)) :
    x = ∑ j : Fin m, x j • coordinateVector j := by
  ext i
  simp [coordinateVector, euclidean_sum_apply, Pi.single_apply, eq_comm]

theorem coordinateRestriction_adjoint_apply {m n : ℕ} (idx : Fin m ↪ Fin n)
    (x : EuclideanSpace ℂ (Fin m)) :
    (coordinateRestriction idx).adjoint x = ∑ j : Fin m, x j • coordinateVector (idx j) := by
  calc
    _ = (coordinateRestriction idx).adjoint (∑ j : Fin m, x j • coordinateVector j) :=
      congrArg _ (euclidean_coordinate_sum x)
    _ = _ := by simp only [map_sum, map_smul, coordinateRestriction_adjoint_coordinate]

theorem matrix_apply_coordinateVector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A (coordinateVector j)) i = A i j := by
  rw [coordinateVector, Matrix.toEuclideanCLM_toLp]
  simp

theorem submatrix_operator_compression {m n : ℕ} (idx : Fin m ↪ Fin n)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (A.submatrix idx idx) =
      (coordinateRestriction idx).comp
        ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A).comp (coordinateRestriction idx).adjoint) := by
  ext x i
  change (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (A.submatrix idx idx) x) i =
    coordinateRestriction idx (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A ((coordinateRestriction idx).adjoint x)) i
  rw [coordinateRestriction_apply, coordinateRestriction_adjoint_apply]
  change ((Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (A.submatrix idx idx) x).ofLp) i = _
  rw [Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, map_sum, map_smul,
    euclidean_sum_apply, PiLp.smul_apply, matrix_apply_coordinateVector, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  exact mul_comm _ _

theorem principal_submatrix_spectralNorm_le {m n : ℕ} (idx : Fin m ↪ Fin n)
    (A : Matrix (Fin n) (Fin n) ℂ) : spectralNorm (A.submatrix idx idx) ≤ spectralNorm A := by
  rw [spectralNorm_eq_opNorm, spectralNorm_eq_opNorm, submatrix_operator_compression]
  have hR := coordinateRestriction_norm_le_one idx
  have hRa : ‖(coordinateRestriction idx).adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hR
  calc
    _ ≤ ‖coordinateRestriction idx‖ *
        ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A).comp (coordinateRestriction idx).adjoint‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖coordinateRestriction idx‖ *
        (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A‖ * ‖(coordinateRestriction idx).adjoint‖) := by
      exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
    _ ≤ 1 * (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A‖ * 1) := by gcongr
    _ = _ := by ring

end SchurFormal.MatrixCompression
