module

public import Schur.FrameDiscard
public import Schur.MatrixCompression

/-! Unit-column eigenvectors and bounded rank-one spectral projectors
give the m K condition estimate, through the actual inverse rows. -/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace SchurFormal.ProjectorConditioning

set_option backward.isDefEq.respectTransparency false

open MatrixNewton EigenvectorConstruction RangeAlignment

@[expose] noncomputable def basisProjector {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (i : Fin m) :=
  similarDiagonal V (Pi.single i 1)

theorem selector_apply {m : ℕ} (i : Fin m) (x : EuclideanSpace ℂ (Fin m)) :
    Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (Matrix.diagonal (Pi.single i 1)) x =
      x i • coordinateVector i := by
  classical
  ext k
  change ((Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (Matrix.diagonal (Pi.single i 1)) x).ofLp) k = _
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_diagonal]
  by_cases h : k = i <;> simp [coordinateVector, Pi.single_apply, h, eq_comm]

theorem selector_hermitian {m : ℕ} (i : Fin m) :
    (Matrix.diagonal (Pi.single i (1 : ℂ))).conjTranspose = Matrix.diagonal (Pi.single i 1) := by
  classical
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext k
  by_cases h : k = i <;> simp [Pi.single_apply, h, eq_comm]

theorem apply_coordinate_eq_column {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) :
    Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) A (coordinateVector i) = qrColumn A i := by
  ext k
  exact MatrixCompression.matrix_apply_coordinateVector A k i

theorem inverse_adjoint_column_eq {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (i : Fin m)
    (hcol : ‖qrColumn (V : Matrix (Fin m) (Fin m) ℂ) i‖ = 1) :
    Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (basisProjector V i).conjTranspose
      (qrColumn (V : Matrix (Fin m) (Fin m) ℂ) i) =
        qrColumn ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹).conjTranspose i := by
  have hcoord : (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ)
      (V : Matrix (Fin m) (Fin m) ℂ).conjTranspose
        (qrColumn (V : Matrix (Fin m) (Fin m) ℂ) i)) i = 1 := by
    rw [← qrColumn_mul]
    change ((V : Matrix (Fin m) (Fin m) ℂ).conjTranspose * V) i i = 1
    rw [← qrColumn_inner_eq, inner_self_eq_norm_sq_to_K, hcol]
    norm_num
  have hstar : (basisProjector V i).conjTranspose =
      ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹).conjTranspose *
        Matrix.diagonal (Pi.single i 1) * (V : Matrix (Fin m) (Fin m) ℂ).conjTranspose := by
    unfold basisProjector similarDiagonal
    rw [← unit_matrix_inv, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, selector_hermitian]
    simp only [mul_assoc]
  rw [hstar, matrix_toEuclideanCLM_mul_apply, matrix_toEuclideanCLM_mul_apply,
    selector_apply, hcoord, one_smul, apply_coordinate_eq_column]

theorem normalized_eigenbasis_condition {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (K : ℝ) (hK : 0 ≤ K)
    (hcol : ∀ i, ‖qrColumn (V : Matrix (Fin m) (Fin m) ℂ) i‖ = 1)
    (hproj : ∀ i, spectralNorm (basisProjector V i) ≤ K) :
    spectralNorm (V : Matrix (Fin m) (Fin m) ℂ) *
      spectralNorm ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ (m : ℝ) * K := by
  have hV : spectralNorm (V : Matrix (Fin m) (Fin m) ℂ) ≤ Real.sqrt (m : ℝ) := by
    simpa only [mul_one] using spectralNorm_le_sqrt_card_mul_column_bound
      (V : Matrix (Fin m) (Fin m) ℂ) 1 zero_le_one (fun i => (hcol i).le)
  have hrows (i : Fin m) : ‖qrColumn ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹).conjTranspose i‖ ≤ K := by
    rw [← inverse_adjoint_column_eq V i (hcol i)]
    calc
      _ ≤ ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (basisProjector V i).conjTranspose‖ *
          ‖qrColumn (V : Matrix (Fin m) (Fin m) ℂ) i‖ :=
        (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (basisProjector V i).conjTranspose).le_opNorm _
      _ = spectralNorm (basisProjector V i) := by
        rw [← spectralNorm_eq_opNorm, spectralNorm_conjTranspose, hcol i, mul_one]
      _ ≤ K := hproj i
  have hVi : spectralNorm ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ Real.sqrt (m : ℝ) * K := by
    rw [← spectralNorm_conjTranspose]
    exact spectralNorm_le_sqrt_card_mul_column_bound _ K hK hrows
  calc
    _ ≤ Real.sqrt (m : ℝ) * (Real.sqrt (m : ℝ) * K) :=
      mul_le_mul hV hVi (spectralNorm_nonneg _) (Real.sqrt_nonneg _)
    _ = (m : ℝ) * K := by
      rw [← mul_assoc, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg m)]

end SchurFormal.ProjectorConditioning
