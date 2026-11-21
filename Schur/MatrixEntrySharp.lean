module

public import Schur.FrobeniusMask
public import Mathlib.Tactic

/-! The sharp dimension factor for a uniform complex entry bound. -/

public section
namespace SchurFormal

theorem matrixFrobeniusNorm_le_card_mul_entry_bound {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hentry : ∀ i j, ‖A i j‖ ≤ M) :
    matrixFrobeniusNorm A ≤ (n : ℝ) * M := by
  rw [matrixFrobeniusNorm_eq_entry_sum]
  apply Real.sqrt_le_iff.mpr
  constructor
  · positivity
  · have hs : (∑ i, ∑ j, ‖A i j‖ ^ 2) ≤ ∑ _i : Fin n, ∑ _j : Fin n, M ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      have he := hentry i j
      nlinarith [norm_nonneg (A i j)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
    nlinarith

theorem spectralNorm_le_card_mul_entry_bound {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (M : ℝ) (hM : 0 ≤ M)
    (hentry : ∀ i j, ‖A i j‖ ≤ M) :
    spectralNorm A ≤ (n : ℝ) * M :=
  (spectralNorm_le_matrixFrobeniusNorm A).trans
    (matrixFrobeniusNorm_le_card_mul_entry_bound A M hM hentry)

end SchurFormal
