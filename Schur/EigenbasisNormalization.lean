module

public import Schur.ProjectorConditioning
public import Schur.RobustEigenbasis

/-! Column normalization preserves every spectral projector and supplies
an actual well-conditioned diagonaliser without a normalization premise. -/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace SchurFormal.ProjectorConditioning

set_option backward.isDefEq.respectTransparency false

open MatrixNewton EigenvectorConstruction RangeAlignment

theorem unit_column_ne_zero {m : ℕ} (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (i : Fin m) :
    qrColumn (V : Matrix (Fin m) (Fin m) ℂ) i ≠ 0 := by
  intro hz
  have hzero (k : Fin m) : (V : Matrix (Fin m) (Fin m) ℂ) k i = 0 :=
    congrArg (fun x : EuclideanSpace ℂ (Fin m) => x k) hz
  have ht := congrArg (fun A : Matrix (Fin m) (Fin m) ℂ => A i i) V.inv_val
  simp only [Matrix.mul_apply, hzero, mul_zero, Finset.sum_const_zero, Matrix.one_apply, ite_true] at ht
  norm_num at ht

theorem exists_column_normalization {m : ℕ} (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) :
    ∃ W : (Matrix (Fin m) (Fin m) ℂ)ˣ,
      (∀ i, ‖qrColumn (W : Matrix (Fin m) (Fin m) ℂ) i‖ = 1) ∧
      (∀ lam : Fin m → ℂ, similarDiagonal W lam = similarDiagonal V lam) := by
  classical
  let d : Fin m → ℂ := fun i => (‖qrColumn (V : Matrix (Fin m) (Fin m) ℂ) i‖ : ℂ)⁻¹
  have hd (i : Fin m) : d i ≠ 0 := by
    apply inv_ne_zero
    exact_mod_cast (norm_ne_zero_iff.mpr (unit_column_ne_zero V i))
  have hD : IsUnit (Matrix.diagonal d) := by
    have ht := similarDiagonal_isUnit (1 : (Matrix (Fin m) (Fin m) ℂ)ˣ) d hd
    simpa only [similarDiagonal, Units.val_one, inv_one, one_mul, mul_one] using ht
  let D : (Matrix (Fin m) (Fin m) ℂ)ˣ := hD.unit
  have hDval : (D : Matrix (Fin m) (Fin m) ℂ) = Matrix.diagonal d := hD.unit_spec
  refine ⟨V * D, ?_, ?_⟩
  · intro i
    have hcol : qrColumn ((V * D : (Matrix (Fin m) (Fin m) ℂ)ˣ) : Matrix (Fin m) (Fin m) ℂ) i =
        d i • qrColumn (V : Matrix (Fin m) (Fin m) ℂ) i := by
      ext k
      change ((V : Matrix (Fin m) (Fin m) ℂ) * (D : Matrix (Fin m) (Fin m) ℂ)) k i =
        d i * (V : Matrix (Fin m) (Fin m) ℂ) k i
      rw [hDval, Matrix.mul_diagonal]
      exact mul_comm _ _
    rw [hcol, norm_smul]
    have hn : ‖qrColumn (V : Matrix (Fin m) (Fin m) ℂ) i‖ ≠ 0 :=
      norm_ne_zero_iff.mpr (unit_column_ne_zero V i)
    simp only [d, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ hn
  · intro lam
    have hcomm : (D : Matrix (Fin m) (Fin m) ℂ) * Matrix.diagonal lam =
        Matrix.diagonal lam * (D : Matrix (Fin m) (Fin m) ℂ) := by
      rw [hDval, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      exact mul_comm _ _
    have hcancel : (D : Matrix (Fin m) (Fin m) ℂ) *
        ((D⁻¹ : (Matrix (Fin m) (Fin m) ℂ)ˣ) : Matrix (Fin m) (Fin m) ℂ) = 1 := D.val_inv
    have hdiag : similarDiagonal D lam = Matrix.diagonal lam := by
      unfold similarDiagonal
      rw [hcomm, mul_assoc, hcancel, mul_one]
    rw [← similarDiagonal_product V D lam, hdiag]
    rfl

theorem eigenbasis_condition_of_projectors {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (K : ℝ) (hK : 0 ≤ K)
    (hproj : ∀ i, spectralNorm (basisProjector V i) ≤ K) :
    ∃ W : (Matrix (Fin m) (Fin m) ℂ)ˣ,
      (∀ lam : Fin m → ℂ, similarDiagonal W lam = similarDiagonal V lam) ∧
      spectralNorm (W : Matrix (Fin m) (Fin m) ℂ) *
        spectralNorm ((W : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ (m : ℝ) * K := by
  obtain ⟨W, hcol, hdiag⟩ := exists_column_normalization V
  refine ⟨W, hdiag, normalized_eigenbasis_condition W K hK hcol ?_⟩
  intro i
  change spectralNorm (similarDiagonal W (Pi.single i 1)) ≤ K
  rw [hdiag]
  exact hproj i

end SchurFormal.ProjectorConditioning
