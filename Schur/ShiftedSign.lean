module
public import Schur.CheckedSignIteration
public import Schur.SpectralHalfLabels
public import Schur.GlobalSpectralInvariant
public import Schur.ComputedProjector
public section
open scoped Matrix Matrix.Norms.L2Operator
namespace SchurFormal.ShiftedSign
set_option backward.isDefEq.respectTransparency false
open MatrixNewton EigenvectorConstruction SpectralHalfLabels

@[expose] noncomputable def orientationScalar (horizontal : Bool) : ℂ :=
  if horizontal then -Complex.I else 1

@[expose] noncomputable def shiftedEigenvalues {m : ℕ} (horizontal : Bool)
    (lam : Fin m → ℂ) (cut : ℝ) : Fin m → ℂ :=
  fun i => orientationScalar horizontal*lam i-(cut : ℂ)

theorem shiftReference_diagonalization {m : ℕ} (horizontal : Bool)
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ) (cut : ℝ) :
    shiftReference horizontal (similarDiagonal V lam) cut =
      similarDiagonal V (shiftedEigenvalues horizontal lam cut) := by
  have hO : shiftOrientation horizontal (similarDiagonal V lam) =
      similarDiagonal V (fun i => orientationScalar horizontal*lam i) := by
    cases horizontal with
    | false => simp [shiftOrientation,orientationScalar]
    | true =>
      simpa only [shiftOrientation,orientationScalar,ite_true] using
        (similarDiagonal_smul V (-Complex.I) lam).symm
  have hc : (cut : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) =
      similarDiagonal V (fun _ => (cut : ℂ)) := by
    rw [← similarDiagonal_one V,← similarDiagonal_smul]
    simp only [mul_one]
  rw [shiftReference,hO,hc,← similarDiagonal_sub]
  rfl

theorem shiftReference_norm {m : ℕ} (hm : 0 < m) (horizontal : Bool)
    (C : Matrix (Fin m) (Fin m) ℂ) (cut : ℝ)
    (hC : spectralNorm C ≤ 3) (hc : |cut| ≤ 5) :
    spectralNorm (shiftReference horizontal C cut) ≤ 8 := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hcut : spectralNorm ((cut : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ)) = |cut| := by
    rw [spectralNorm_smul,spectralNorm_one,mul_one,Complex.norm_real,Real.norm_eq_abs]
  have ht := spectralNorm_sub_le (shiftOrientation horizontal C)
    ((cut : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ))
  rw [shiftOrientation_norm,hcut] at ht
  exact ht.trans (by linarith)

theorem shiftedEigenvalues_norm {m : ℕ} (hm : 0 < m) (horizontal : Bool)
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ) (cut : ℝ)
    (hC : spectralNorm (similarDiagonal V lam) ≤ 3) (hc : |cut| ≤ 5) (i : Fin m) :
    ‖shiftedEigenvalues horizontal lam cut i‖ ≤ 8 := by
  let : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  have hmemb := similarDiagonal_eigenvalue_mem_spectrum V (shiftedEigenvalues horizontal lam cut) i
  have hn := spectrum.norm_le_norm_of_mem hmemb
  rw [← spectralNorm_eq_l2_opNorm,← shiftReference_diagonalization] at hn
  exact hn.trans (shiftReference_norm hm horizontal _ cut hC hc)

theorem shifted_negativeProjector {m : ℕ} (horizontal : Bool)
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ) (cut : ℝ) :
    ComputedProjector.negativeProjector V (shiftedEigenvalues horizontal lam cut) =
      similarDiagonal V (halfSelector lam (orientationScalar horizontal) cut) := by
  unfold ComputedProjector.negativeProjector
  congr 1
  funext i
  simp only [shiftedEigenvalues,halfSelector,Complex.sub_re,Complex.ofReal_re,sub_pos]

theorem shifted_projector_commutes {m : ℕ} (horizontal : Bool)
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ) (cut : ℝ) :
    similarDiagonal V lam * ComputedProjector.negativeProjector V (shiftedEigenvalues horizontal lam cut) =
      ComputedProjector.negativeProjector V (shiftedEigenvalues horizontal lam cut) * similarDiagonal V lam := by
  rw [shifted_negativeProjector,similarDiagonal_mul,similarDiagonal_mul]
  congr 1
  funext i
  exact mul_comm _ _

theorem shifted_scalarOrbitBound (eta : ℝ) (heta : 0 < eta) :
    scalarOrbitBound 8 (eta/2) = 162/eta := by
  unfold scalarOrbitBound
  field_simp
  <;> ring
end SchurFormal.ShiftedSign
