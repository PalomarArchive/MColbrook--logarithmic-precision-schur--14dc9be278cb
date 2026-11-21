module

public import Schur.GaussianPhysicalRows
public import Schur.GaussianRowUnitary

/-! Literal affine matrix action under the Gaussian column unitary. -/

public section
namespace SchurFormal.Gaussian
open MeasureTheory SchurFormal.MatrixCompression
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def literalRowMatrix {n : ℕ}
    (rows : Fin n → EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => (rows i).ofLp j

theorem rowMatrix_operator_columns {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A x =
      ∑ j : Fin n, x.ofLp j • WithLp.toLp 2 (A.col j) := by
  apply WithLp.ofLp_injective
  funext i
  rw [Matrix.ofLp_toEuclideanCLM, euclidean_sum_apply]
  change (∑ j : Fin n, A i j * x.ofLp j) = ∑ j : Fin n, x.ofLp j * A i j
  apply Finset.sum_congr rfl
  intro j hj
  exact mul_comm _ _

theorem leftRows_column {n : ℕ}
    (W : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (rows : Fin n → EuclideanSpace ℂ (Fin n)) (j : Fin n) :
    WithLp.toLp 2 ((literalRowMatrix (leftRows W rows)).col j) =
      W (WithLp.toLp 2 ((literalRowMatrix rows).col j)) := by
  apply WithLp.ofLp_injective
  funext i
  rfl

theorem leftRows_operator {n : ℕ}
    (W : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (rows : Fin n → EuclideanSpace ℂ (Fin n)) (x : EuclideanSpace ℂ (Fin n)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (literalRowMatrix (leftRows W rows)) x =
      W (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (literalRowMatrix rows) x) := by
  calc
    _ = ∑ j : Fin n, x.ofLp j •
        WithLp.toLp 2 ((literalRowMatrix (leftRows W rows)).col j) :=
      rowMatrix_operator_columns _ x
    _ = ∑ j : Fin n, x.ofLp j •
        W (WithLp.toLp 2 ((literalRowMatrix rows).col j)) := by
      simp_rw [leftRows_column]
    _ = W (∑ j : Fin n, x.ofLp j • WithLp.toLp 2 ((literalRowMatrix rows).col j)) := by
      simp only [map_sum, map_smul]
    _ = _ := congrArg W (rowMatrix_operator_columns (literalRowMatrix rows) x).symm

theorem matrixFromRows_operator_decomposition {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma : ℝ)
    (rows : Fin n → EuclideanSpace ℂ (Fin n)) (x : EuclideanSpace ℂ (Fin n)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (matrixFromRows A sigma rows) x =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A x +
        (sigma : ℂ) • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (literalRowMatrix rows) x := by
  apply WithLp.ofLp_injective
  funext i
  have hn :
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (literalRowMatrix rows) x).ofLp i =
      ∑ j : Fin n, (rows i).ofLp j * x.ofLp j := by
    rw [Matrix.ofLp_toEuclideanCLM]
    rfl
  change (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
    (matrixFromRows A sigma rows) x).ofLp i = _ +
    (sigma : ℂ) * (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
      (literalRowMatrix rows) x).ofLp i
  rw [matrixFromRows_operator_coordinate, hn]
  rfl

@[expose] noncomputable def leftMeanMatrix {n : ℕ}
    (W : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).symm
    (W.toContinuousLinearMap.comp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A))

theorem leftMeanMatrix_apply {n : ℕ}
    (W : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℂ) (x : EuclideanSpace ℂ (Fin n)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (leftMeanMatrix W A) x =
      W (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A x) := by
  have h := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).apply_symm_apply
    (W.toContinuousLinearMap.comp (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A))
  exact congrArg
    (fun F : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) => F x) h

theorem leftRows_affine_operator {n : ℕ}
    (W : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma : ℝ)
    (rows : Fin n → EuclideanSpace ℂ (Fin n)) (x : EuclideanSpace ℂ (Fin n)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
      (matrixFromRows (leftMeanMatrix W A) sigma (leftRows W rows)) x =
      W (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (matrixFromRows A sigma rows) x) := by
  calc
    _ = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (leftMeanMatrix W A) x +
        (sigma : ℂ) • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
          (literalRowMatrix (leftRows W rows)) x :=
      matrixFromRows_operator_decomposition _ sigma _ x
    _ = W (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A x) +
        (sigma : ℂ) • W (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
          (literalRowMatrix rows) x) := by rw [leftMeanMatrix_apply, leftRows_operator]
    _ = W (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A x +
        (sigma : ℂ) • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
          (literalRowMatrix rows) x) := by simp only [map_add, map_smul]
    _ = _ := congrArg W (matrixFromRows_operator_decomposition A sigma rows x).symm

theorem leftRows_measurable {n : ℕ}
    (W : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    Measurable (leftRows W) := by
  have hf : Measurable (fun rows : Fin n → EuclideanSpace ℂ (Fin n) =>
      fun i : Fin n => W (rows i)) := by fun_prop
  change Measurable (transposeRows n ∘
    (fun rows : Fin n → EuclideanSpace ℂ (Fin n) => fun i : Fin n => W (rows i)) ∘
      transposeRows n)
  exact (transposeRows_measurable n).comp (hf.comp (transposeRows_measurable n))

#print axioms rowMatrix_operator_columns
#print axioms leftRows_column
#print axioms leftRows_operator
#print axioms matrixFromRows_operator_decomposition
#print axioms leftMeanMatrix_apply
#print axioms leftRows_affine_operator
#print axioms leftRows_measurable
end SchurFormal.Gaussian
