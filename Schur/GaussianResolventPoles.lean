module

public import Schur.GaussianPoleArea
public import Schur.MatrixNewton

/-! Actual finite partial fractions of a diagonalised matrix resolvent. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator
open SchurFormal.MatrixNewton

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def resolventResidue {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (i j : Fin n) : EuclideanSpace ℂ (Fin n) :=
  (((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) i j) •
    WithLp.toLp 2 (fun k => (V : Matrix (Fin n) (Fin n) ℂ) k i)

/-- Entrywise matrix algebra gives the residues without functional calculus. -/
theorem inverseColumn_similarDiagonal {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ)
    (hlam : ∀ i, lam i ≠ 0) (j : Fin n) :
    inverseColumn (similarDiagonal V lam) j =
      ∑ i, (lam i)⁻¹ • resolventResidue V i j := by
  unfold inverseColumn
  rw [similarDiagonal_inv V lam hlam]
  apply WithLp.ofLp_injective
  funext k
  simp [similarDiagonal, resolventResidue, Matrix.mul_apply,
    Matrix.diagonal, Matrix.mulVec_single, Matrix.col, mul_left_comm,
    mul_assoc]

theorem resolventColumn_partialFractions {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ)
    (z : ℂ) (hz : ∀ i, z ≠ lam i) (j : Fin n) :
    inverseColumn (z • (1 : Matrix (Fin n) (Fin n) ℂ) - similarDiagonal V lam) j =
      ∑ i, (z - lam i)⁻¹ • resolventResidue V i j := by
  rw [similarDiagonal_scalar_sub]
  exact inverseColumn_similarDiagonal V _ (fun i => sub_ne_zero.mpr (hz i)) j

/-- The other poles are uniformly bounded on a disk whose radius is at most
half each distance to the remaining centres. -/
theorem finitePole_remainder_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (lam : ι → ℂ) (residue : ι → E) (i : ι) (rho : ℝ) (hrho : 0 < rho)
    (hsep : ∀ k, k ≠ i → 2 * rho ≤ ‖lam i - lam k‖)
    (z : ℂ) (hz : ‖z - lam i‖ < rho) :
    ‖∑ k ∈ Finset.univ.erase i, (z - lam k)⁻¹ • residue k‖ ≤
      ∑ k ∈ Finset.univ.erase i, 2 * ‖residue k‖ / ‖lam i - lam k‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  have hki : k ≠ i := (Finset.mem_erase.mp hk).1
  have hgap : 0 < ‖lam i - lam k‖ := lt_of_lt_of_le (by positivity) (hsep k hki)
  have htri : ‖lam i - lam k‖ ≤ ‖z - lam i‖ + ‖z - lam k‖ := by
    calc
      _ = ‖(lam i - z) + (z - lam k)‖ := by congr 1; ring
      _ ≤ ‖lam i - z‖ + ‖z - lam k‖ := norm_add_le _ _
      _ = ‖z - lam i‖ + ‖z - lam k‖ := by rw [norm_sub_rev (lam i) z]
  have hden : ‖lam i - lam k‖ / 2 ≤ ‖z - lam k‖ := by
    nlinarith [hsep k hki]
  have hzpos : 0 < ‖z - lam k‖ := lt_of_lt_of_le (half_pos hgap) hden
  rw [norm_smul, norm_inv]
  have hnorm := norm_nonneg (residue k)
  apply (le_div_iff₀ hgap).mpr
  have hmul : ‖lam i - lam k‖ ≤ 2 * ‖z - lam k‖ := by linarith
  have hinv : ‖z - lam k‖⁻¹ * ‖lam i - lam k‖ ≤ 2 := by
    exact (inv_mul_le_iff₀ hzpos).mpr (by simpa only [mul_comm] using hmul)
  nlinarith [mul_le_mul_of_nonneg_right hinv hnorm]

#print axioms inverseColumn_similarDiagonal
#print axioms resolventColumn_partialFractions
#print axioms finitePole_remainder_bound

end SchurFormal.Gaussian
