module

public import Schur.GaussianAreaMajorant
public import Schur.GaussianPoleAreaTheorem
public import Schur.GaussianEigenbasis
public import Schur.EigenbasisResidues

/-! The area majorant controls an actual diagonaliser, without a measurable
eigenbasis selection or a conditioning assumption. -/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator
open SchurFormal.MatrixNewton

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

@[expose] def HasConditionedSimpleBasis {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) : Prop :=
  ∃ (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ),
    Function.Injective lam ∧ M = similarDiagonal V lam ∧
      spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
        spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ t

theorem diagonalizer_residues_le_areaMajorant {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ)
    (hinj : Function.Injective lam) (hnorm : spectralNorm (similarDiagonal V lam) ≤ 2) :
    ENNReal.ofReal (∑ i, ∑ j, ‖resolventResidue V i j‖ ^ 2) ≤
      matrixAreaMajorant (similarDiagonal V lam) := by
  rw [Finset.sum_comm, ENNReal.ofReal_sum_of_nonneg
    (fun j _ => Finset.sum_nonneg (fun i _ => sq_nonneg ‖resolventResidue V i j‖))]
  unfold matrixAreaMajorant
  apply Finset.sum_le_sum
  intro j _
  exact resolventColumn_area_liminf V lam hinj hnorm j areaSequence areaSequence_pos areaSequence_tendsto

theorem conditionedSimpleBasis_of_areaMajorant {n : ℕ} (hn : 0 < n)
    (M : Matrix (Fin n) (Fin n) ℂ) (hsep : M.charpoly.Separable)
    (hnorm : spectralNorm M ≤ 2) (t : ℝ) (ht : 0 < t)
    (harea : matrixAreaMajorant M ≤ ENNReal.ofReal (t ^ 2 / (n : ℝ))) :
    HasConditionedSimpleBasis M t := by
  classical
  obtain ⟨V, lam, hinj, hM⟩ := exists_simple_diagonalization_of_charpoly_separable M hsep
  have hnormV : spectralNorm (similarDiagonal V lam) ≤ 2 := by simpa only [← hM] using hnorm
  have hlow := diagonalizer_residues_le_areaMajorant V lam hinj hnormV
  rw [← hM] at hlow
  have hbound : (∑ i, ∑ j, ‖resolventResidue V i j‖ ^ 2) ≤ t ^ 2 / (n : ℝ) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hlow.trans harea)
  obtain ⟨W, hsame, hcondition⟩ := ProjectorConditioning.eigenbasis_condition_square_residues V
  have hres (i j : Fin n) :
      ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹ i j) • qrColumn (V : Matrix (Fin n) (Fin n) ℂ) i =
        resolventResidue V i j := rfl
  simp only [hres] at hcondition
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmul : (n : ℝ) * (∑ i, ∑ j, ‖resolventResidue V i j‖ ^ 2) ≤ t ^ 2 := by
    have h := (le_div_iff₀ hnR).mp hbound
    nlinarith
  have hnonneg : 0 ≤ spectralNorm (W : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((W : Matrix (Fin n) (Fin n) ℂ)⁻¹) :=
    mul_nonneg (spectralNorm_nonneg _) (spectralNorm_nonneg _)
  have hcond : spectralNorm (W : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((W : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ t := by
    nlinarith [hcondition.trans hmul]
  exact ⟨W, lam, hinj, hM.trans (hsame lam).symm, hcond⟩

#print axioms diagonalizer_residues_le_areaMajorant
#print axioms conditionedSimpleBasis_of_areaMajorant

end SchurFormal.Gaussian
