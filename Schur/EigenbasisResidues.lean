module

public import Schur.EigenbasisNormalization

/-! The actual column-normalized eigenbasis obeys the squared residue sum
bound needed for Gaussian conditioning, in addition to the block m K bound. -/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace SchurFormal.ProjectorConditioning

set_option backward.isDefEq.respectTransparency false

open MatrixNewton EigenvectorConstruction RangeAlignment

theorem inverse_adjoint_column_norm_le {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ)
    (hcol : ∀ i, ‖qrColumn (V : Matrix (Fin m) (Fin m) ℂ) i‖ = 1) (i : Fin m) :
    ‖qrColumn ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹).conjTranspose i‖ ≤ spectralNorm (basisProjector V i) := by
  rw [← inverse_adjoint_column_eq V i (hcol i)]
  calc
    _ ≤ ‖Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (basisProjector V i).conjTranspose‖ *
        ‖qrColumn (V : Matrix (Fin m) (Fin m) ℂ) i‖ :=
      (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (basisProjector V i).conjTranspose).le_opNorm _
    _ = _ := by rw [← spectralNorm_eq_opNorm, spectralNorm_conjTranspose, hcol i, mul_one]

theorem normalized_condition_square_sum {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ)
    (hcol : ∀ i, ‖qrColumn (V : Matrix (Fin m) (Fin m) ℂ) i‖ = 1) :
    (spectralNorm (V : Matrix (Fin m) (Fin m) ℂ) *
      spectralNorm ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹)) ^ 2 ≤
        (m : ℝ) * ∑ i : Fin m, spectralNorm (basisProjector V i) ^ 2 := by
  let S := ∑ i : Fin m, spectralNorm (basisProjector V i) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hV : spectralNorm (V : Matrix (Fin m) (Fin m) ℂ) ≤ Real.sqrt (m : ℝ) := by
    simpa only [mul_one] using spectralNorm_le_sqrt_card_mul_column_bound
      (V : Matrix (Fin m) (Fin m) ℂ) 1 zero_le_one (fun i => (hcol i).le)
  have hVi : spectralNorm ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ Real.sqrt S := by
    rw [← spectralNorm_conjTranspose]
    apply (spectralNorm_le_matrixFrobeniusNorm _).trans
    apply Real.sqrt_le_sqrt
    apply Finset.sum_le_sum
    intro i hi
    have ht := inverse_adjoint_column_norm_le V hcol i
    nlinarith [norm_nonneg (qrColumn ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹).conjTranspose i),
      spectralNorm_nonneg (basisProjector V i)]
  have hc := mul_le_mul hV hVi (spectralNorm_nonneg _) (Real.sqrt_nonneg _)
  have hc0 : 0 ≤ spectralNorm (V : Matrix (Fin m) (Fin m) ℂ) *
      spectralNorm ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹) :=
    mul_nonneg (spectralNorm_nonneg _) (spectralNorm_nonneg _)
  have ht := pow_le_pow_left₀ hc0 hc 2
  simpa only [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m), Real.sq_sqrt hS] using ht

theorem basisProjector_column {m : ℕ} (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (i j : Fin m) :
    qrColumn (basisProjector V i) j =
      ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹ i j) • qrColumn (V : Matrix (Fin m) (Fin m) ℂ) i := by
  unfold basisProjector similarDiagonal
  rw [← unit_matrix_inv, qrColumn_mul, matrix_toEuclideanCLM_mul_apply,
    selector_apply, map_smul, apply_coordinate_eq_column]
  rfl

theorem projector_frobenius_square_residues {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (i : Fin m) :
    matrixFrobeniusNorm (basisProjector V i) ^ 2 =
      ∑ j : Fin m, ‖((V : Matrix (Fin m) (Fin m) ℂ)⁻¹ i j) •
        qrColumn (V : Matrix (Fin m) (Fin m) ℂ) i‖ ^ 2 := by
  rw [matrixFrobeniusNorm, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [basisProjector_column]

theorem eigenbasis_condition_square_residues {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) :
    ∃ W : (Matrix (Fin m) (Fin m) ℂ)ˣ,
      (∀ lam : Fin m → ℂ, similarDiagonal W lam = similarDiagonal V lam) ∧
      (spectralNorm (W : Matrix (Fin m) (Fin m) ℂ) *
        spectralNorm ((W : Matrix (Fin m) (Fin m) ℂ)⁻¹)) ^ 2 ≤
          (m : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
            ‖((V : Matrix (Fin m) (Fin m) ℂ)⁻¹ i j) •
              qrColumn (V : Matrix (Fin m) (Fin m) ℂ) i‖ ^ 2 := by
  obtain ⟨W, hcol, hdiag⟩ := exists_column_normalization V
  refine ⟨W, hdiag, (normalized_condition_square_sum W hcol).trans ?_⟩
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg m)
  apply Finset.sum_le_sum
  intro i hi
  have hPi : basisProjector W i = basisProjector V i := hdiag (Pi.single i 1)
  rw [hPi, ← projector_frobenius_square_residues]
  have ht := spectralNorm_le_matrixFrobeniusNorm (basisProjector V i)
  nlinarith [spectralNorm_nonneg (basisProjector V i), matrixFrobeniusNorm_nonneg (basisProjector V i)]

end SchurFormal.ProjectorConditioning
