module

public import Schur.GaussianDiagonalFrame

/-! A close pair of eigenvalues produces an actual two-dimensional left frame
with shifted-adjoint norm at most the original basis condition number times
the disk radius. -/

public section
namespace SchurFormal.Gaussian
open SchurFormal.MatrixNewton
set_option backward.isDefEq.respectTransparency false

theorem shiftedAdjoint_operator_diagonalization {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (z : ℂ) :
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
      (similarDiagonal V lam - z • 1)).adjoint =
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
      (similarDiagonal (star V⁻¹) (fun i => star (lam i - z))) := by
  have h := map_star (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ))
    (similarDiagonal V lam - z • 1)
  rw [ContinuousLinearMap.star_eq_adjoint] at h
  rw [← h, similarDiagonal_shift_scalar, star_similarDiagonal_eq]

theorem close_labels_left_frame {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ)
    (idx : Fin 2 ↪ Fin n) (z : ℂ) (r : ℝ) (hr : 0 ≤ r)
    (hlabels : ∀ j : Fin 2, ‖lam (idx j) - z‖ ≤ r) :
    ∃ U : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
          (similarDiagonal V lam - z • 1)).adjoint.comp U.toContinuousLinearMap‖ ≤
        (spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
          spectralNorm (V : Matrix (Fin n) (Fin n) ℂ)⁻¹) * r := by
  let W : (Matrix (Fin n) (Fin n) ℂ)ˣ := star V⁻¹
  let mu : Fin n → ℂ := fun i => star (lam i - z)
  let L := matrixUnitEuclideanEquiv W
  let S := coordinateInclusionIsometry idx
  let A := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (similarDiagonal W mu)
  let D := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
    (Matrix.diagonal (fun j => mu (idx j)))
  have hrel (v : DetectorSpace) : A (L (S v)) = L (S (D v)) := by
    change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (similarDiagonal W mu)
        (matrixUnitEuclideanEquiv W (coordinateInclusionIsometry idx v)) =
      matrixUnitEuclideanEquiv W
        (coordinateInclusionIsometry idx
          (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
            (Matrix.diagonal (fun j => mu (idx j))) v))
    rw [similarDiagonal_operator_basis_action, diagonal_coordinate_inclusion]
  obtain ⟨U, hU⟩ := exists_conditioned_invariant_frame L S A D hrel
  have hnL : ‖L.toContinuousLinearMap‖ =
      spectralNorm (V : Matrix (Fin n) (Fin n) ℂ)⁻¹ := by
    rw [matrixUnitEuclideanEquiv_norm]
    change spectralNorm (star ((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
      Matrix (Fin n) (Fin n) ℂ)) = _
    rw [Matrix.star_eq_conjTranspose, spectralNorm_conjTranspose, Matrix.coe_units_inv]
  have hnLi : ‖L.symm.toContinuousLinearMap‖ =
      spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) := by
    rw [matrixUnitEuclideanEquiv_symm_toCLM_units]
    have hw : (star V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)⁻¹ = star V := by simp
    change ‖(matrixUnitEuclideanEquiv ((star V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)⁻¹)).toContinuousLinearMap‖ = _
    rw [hw, matrixUnitEuclideanEquiv_norm]
    change spectralNorm (star (V : Matrix (Fin n) (Fin n) ℂ)) = _
    rw [Matrix.star_eq_conjTranspose, spectralNorm_conjTranspose]
  have hD : ‖D‖ ≤ r := by
    change ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (Matrix.diagonal (fun j => mu (idx j)))‖ ≤ r
    rw [← spectralNorm_eq_opNorm]
    apply spectralNorm_diagonal_le _ r hr
    intro j
    change ‖star (lam (idx j) - z)‖ ≤ r
    rw [norm_star]
    exact hlabels j
  rw [hnL, hnLi] at hU
  have hb : ‖A.comp U.toContinuousLinearMap‖ ≤
      (spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
        spectralNorm (V : Matrix (Fin n) (Fin n) ℂ)⁻¹) * r := by
    calc
      _ ≤ spectralNorm (V : Matrix (Fin n) (Fin n) ℂ)⁻¹ * ‖D‖ *
          spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) := hU
      _ ≤ spectralNorm (V : Matrix (Fin n) (Fin n) ℂ)⁻¹ * r *
          spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hD (spectralNorm_nonneg _))
          (spectralNorm_nonneg _)
      _ = _ := by ring
  refine ⟨U, ?_⟩
  rw [shiftedAdjoint_operator_diagonalization]
  exact hb

theorem close_labels_left_frame_of_condition {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ)
    (idx : Fin 2 ↪ Fin n) (z : ℂ) (r t : ℝ) (hr : 0 ≤ r)
    (hlabels : ∀ j : Fin 2, ‖lam (idx j) - z‖ ≤ r)
    (hcondition : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm (V : Matrix (Fin n) (Fin n) ℂ)⁻¹ ≤ t) :
    ∃ U : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
        (similarDiagonal V lam - z • 1)).adjoint.comp U.toContinuousLinearMap‖ ≤ t * r := by
  obtain ⟨U, hU⟩ := close_labels_left_frame V lam idx z r hr hlabels
  exact ⟨U, hU.trans (mul_le_mul_of_nonneg_right hcondition hr)⟩

#print axioms shiftedAdjoint_operator_diagonalization
#print axioms close_labels_left_frame
#print axioms close_labels_left_frame_of_condition
end SchurFormal.Gaussian
