module

public import Schur.SpectralNorm
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Data.Matrix.Block
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Tactic

/-! Orthogonal block assembly uses the maximum block norm. It introduces
no square-root dimension factor into the common precision budget. -/

public section

open WithLp
open scoped Matrix Matrix.Norms.L2Operator

namespace SchurFormal.BlockAssembly

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)

@[expose] noncomputable def vectorBlock
    (x : EuclideanSpace ℂ (Σ i, Fin (m i))) (i : ι) : EuclideanSpace ℂ (Fin (m i)) :=
  toLp 2 (fun j => x ⟨i, j⟩)

theorem norm_sq_eq_sum_block_norm_sq (x : EuclideanSpace ℂ (Σ i, Fin (m i))) :
    ‖x‖ ^ 2 = ∑ i : ι, ‖vectorBlock m x i‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_sigma]
  rfl

theorem blockDiagonal_apply_block (A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℂ)
    (x : EuclideanSpace ℂ (Σ i, Fin (m i))) (i : ι) :
    vectorBlock m (Matrix.toEuclideanCLM (n := Σ i, Fin (m i)) (𝕜 := ℂ) (Matrix.blockDiagonal' A) x) i =
      Matrix.toEuclideanCLM (n := Fin (m i)) (𝕜 := ℂ) (A i) (vectorBlock m x i) := by
  ext j
  change ((Matrix.toEuclideanCLM (n := Σ i, Fin (m i)) (𝕜 := ℂ) (Matrix.blockDiagonal' A) x).ofLp) ⟨i, j⟩ =
    ((Matrix.toEuclideanCLM (n := Fin (m i)) (𝕜 := ℂ) (A i) (vectorBlock m x i)).ofLp) j
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
  simp [Matrix.mulVec, dotProduct, Matrix.blockDiagonal', vectorBlock, Fintype.sum_sigma]

theorem blockDiagonal_opNorm_le (A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℂ)
    (M : ℝ) (hM : 0 ≤ M) (hA : ∀ i, ‖A i‖ ≤ M) : ‖Matrix.blockDiagonal' A‖ ≤ M := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro x
  have hb (i : ι) :
      ‖vectorBlock m (Matrix.toEuclideanCLM (n := Σ i, Fin (m i)) (𝕜 := ℂ) (Matrix.blockDiagonal' A) x) i‖ ≤
        M * ‖vectorBlock m x i‖ := by
    rw [blockDiagonal_apply_block]
    exact ((Matrix.toEuclideanCLM (n := Fin (m i)) (𝕜 := ℂ) (A i)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right
        (by simpa only [Matrix.l2_opNorm_toEuclideanCLM] using hA i) (norm_nonneg _))
  have hs : ‖Matrix.toEuclideanCLM (n := Σ i, Fin (m i)) (𝕜 := ℂ) (Matrix.blockDiagonal' A) x‖ ^ 2 ≤
      M ^ 2 * ‖x‖ ^ 2 := by
    rw [norm_sq_eq_sum_block_norm_sq, norm_sq_eq_sum_block_norm_sq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    have ht := hb i
    nlinarith [norm_nonneg (vectorBlock m x i),
      norm_nonneg (vectorBlock m (Matrix.toEuclideanCLM (n := Σ i, Fin (m i)) (𝕜 := ℂ) (Matrix.blockDiagonal' A) x) i)]
  nlinarith [norm_nonneg x,
    norm_nonneg (Matrix.toEuclideanCLM (n := Σ i, Fin (m i)) (𝕜 := ℂ) (Matrix.blockDiagonal' A) x),
    mul_nonneg hM (norm_nonneg x)]

@[expose] noncomputable def reindexStarAlgEquiv {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (e : α ≃ β) :
    Matrix α α ℂ ≃⋆ₐ[ℂ] Matrix β β ℂ :=
  { Matrix.reindexAlgEquiv ℂ ℂ e with
    map_star' := by intro A; ext i j; rfl
    map_smul' := by intro c A; ext i j; rfl }

theorem reindex_opNorm {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (e : α ≃ β) (A : Matrix α α ℂ) :
    ‖Matrix.reindex e e A‖ = ‖A‖ := by
  change ‖(reindexStarAlgEquiv e) A‖ = ‖A‖
  rw [StarAlgEquiv.norm_map]

@[expose] noncomputable def assembledBlocks {n : ℕ} (e : (Σ i, Fin (m i)) ≃ Fin n)
    (A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.reindex e e (Matrix.blockDiagonal' A)

theorem assembledBlocks_spectralNorm_le {n : ℕ} (e : (Σ i, Fin (m i)) ≃ Fin n)
    (A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℂ)
    (M : ℝ) (hM : 0 ≤ M) (hA : ∀ i, spectralNorm (A i) ≤ M) :
    spectralNorm (assembledBlocks m e A) ≤ M := by
  simp only [assembledBlocks, spectralNorm_eq_l2_opNorm, reindex_opNorm]
  exact blockDiagonal_opNorm_le m A M hM (fun i => by simpa only [spectralNorm_eq_l2_opNorm] using hA i)

end SchurFormal.BlockAssembly

namespace SchurFormal.BlockAssembly

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (m : ι → ℕ)

theorem assembledBlocks_sub {n : ℕ} (e : (Σ i, Fin (m i)) ≃ Fin n)
    (A B : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℂ) :
    assembledBlocks m e (A - B) = assembledBlocks m e A - assembledBlocks m e B := by
  change (Matrix.reindexAlgEquiv ℂ ℂ e) (Matrix.blockDiagonal' (A - B)) =
    (Matrix.reindexAlgEquiv ℂ ℂ e) (Matrix.blockDiagonal' A) -
      (Matrix.reindexAlgEquiv ℂ ℂ e) (Matrix.blockDiagonal' B)
  rw [Matrix.blockDiagonal'_sub, map_sub]

theorem blockDiagonal_unitary (A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℂ)
    (hA : ∀ i, A i ∈ Matrix.unitaryGroup (Fin (m i)) ℂ) :
    Matrix.blockDiagonal' A ∈ Matrix.unitaryGroup (Σ i, Fin (m i)) ℂ := by
  constructor
  · change (Matrix.blockDiagonal' A).conjTranspose * Matrix.blockDiagonal' A = 1
    rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
    have hf : (fun i => (A i).conjTranspose * A i) = 1 := by funext i; exact (hA i).1
    rw [hf, Matrix.blockDiagonal'_one]
  · change Matrix.blockDiagonal' A * (Matrix.blockDiagonal' A).conjTranspose = 1
    rw [Matrix.blockDiagonal'_conjTranspose, ← Matrix.blockDiagonal'_mul]
    have hf : (fun i => A i * (A i).conjTranspose) = 1 := by funext i; exact (hA i).2
    rw [hf, Matrix.blockDiagonal'_one]

theorem assembledBlocks_unitary {n : ℕ} (e : (Σ i, Fin (m i)) ≃ Fin n)
    (A : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℂ)
    (hA : ∀ i, A i ∈ Matrix.unitaryGroup (Fin (m i)) ℂ) :
    assembledBlocks m e A ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  have hB := blockDiagonal_unitary m A hA
  let f := reindexStarAlgEquiv e
  change f (Matrix.blockDiagonal' A) ∈ Matrix.unitaryGroup (Fin n) ℂ
  constructor
  · have ht := congrArg (fun T : Matrix (Σ i, Fin (m i)) (Σ i, Fin (m i)) ℂ => f T) hB.1
    simpa only [map_mul, map_star, map_one] using ht
  · have ht := congrArg (fun T : Matrix (Σ i, Fin (m i)) (Σ i, Fin (m i)) ℂ => f T) hB.2
    simpa only [map_mul, map_star, map_one] using ht

theorem assembled_kernel_error {n : ℕ} (e : (Σ i, Fin (m i)) ≃ Fin n)
    (A H : ∀ i, Matrix (Fin (m i)) (Fin (m i)) ℂ) (u : ℝ) (hu : 0 ≤ u)
    (hm : ∀ i, m i ≤ n)
    (hlocal : ∀ i, spectralNorm (H i - A i) ≤ (2 : ℝ)^20 * (m i : ℝ)^6 * u) :
    spectralNorm (assembledBlocks m e H - assembledBlocks m e A) ≤ (2 : ℝ)^20 * (n : ℝ)^6 * u := by
  rw [← assembledBlocks_sub]
  apply assembledBlocks_spectralNorm_le m e (H - A) _ (by positivity)
  intro i
  have hp : (m i : ℝ)^6 ≤ (n : ℝ)^6 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hm i) 6
  exact (hlocal i).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (by positivity)) hu)

end SchurFormal.BlockAssembly
