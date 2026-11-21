module

public import Schur.GaussianUnitMatrix
public import Mathlib.Tactic.NoncommRing

/-! Literal shifted-adjoint diagonalisation and restriction to selected
coordinate eigenvectors. -/

public section
namespace SchurFormal.Gaussian
open SchurFormal.MatrixNewton SchurFormal.MatrixCompression
open SchurFormal.EigenvectorConstruction
set_option backward.isDefEq.respectTransparency false

theorem similarDiagonal_shift_scalar {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (z : ℂ) :
    similarDiagonal V lam - z • 1 = similarDiagonal V (fun i => lam i - z) := by
  have hc : similarDiagonal V (fun _ => z) = z • 1 := by
    have h := similarDiagonal_smul V z (fun _ => 1)
    simpa only [mul_one, similarDiagonal_one] using h
  rw [← hc, ← similarDiagonal_sub]

theorem star_similarDiagonal_eq {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) :
    star (similarDiagonal V lam) =
      similarDiagonal (star V⁻¹) (fun i => star (lam i)) := by
  simp [similarDiagonal, star_mul, Matrix.star_eq_conjTranspose,
    mul_assoc]
  rfl

theorem similarDiagonal_operator_basis_action {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ)
    (v : EuclideanSpace ℂ (Fin n)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (similarDiagonal V lam)
      (matrixUnitEuclideanEquiv V v) =
    matrixUnitEuclideanEquiv V
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal lam) v) := by
  have hm : similarDiagonal V lam * (V : Matrix (Fin n) (Fin n) ℂ) =
      (V : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal lam := by
    unfold similarDiagonal
    calc
      _ = (V : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal lam *
          (((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) *
            (V : Matrix (Fin n) (Fin n) ℂ)) := by noncomm_ring
      _ = _ := by rw [V.inv_mul, mul_one]
  have hop := congrArg
    (fun A : Matrix (Fin n) (Fin n) ℂ =>
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A) hm
  simp only [map_mul] at hop
  have h := congrArg
    (fun F : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) => F v) hop
  exact h

theorem diagonal_operator_coordinate {n : ℕ} (lam : Fin n → ℂ)
    (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal lam) x).ofLp i =
      lam i * x.ofLp i := by
  rw [Matrix.ofLp_toEuclideanCLM]
  simp [Matrix.mulVec_diagonal]

theorem diagonal_coordinate_inclusion {m n : ℕ}
    (idx : Fin m ↪ Fin n) (lam : Fin n → ℂ) (v : EuclideanSpace ℂ (Fin m)) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal lam)
      (coordinateInclusionIsometry idx v) =
    coordinateInclusionIsometry idx
      (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (Matrix.diagonal (fun j => lam (idx j))) v) := by
  have hdiag (k : Fin n) :
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal lam) (coordinateVector k) =
        lam k • coordinateVector k := by
    ext i
    rw [diagonal_operator_coordinate]
    by_cases h : i = k
    · subst i
      simp [coordinateVector]
    · simp [coordinateVector, h]
  change Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (Matrix.diagonal lam)
      ((coordinateRestriction idx).adjoint v) =
    (coordinateRestriction idx).adjoint
      (Matrix.toEuclideanCLM (n := Fin m) (𝕜 := ℂ) (Matrix.diagonal (fun j => lam (idx j))) v)
  rw [coordinateRestriction_adjoint_apply, coordinateRestriction_adjoint_apply]
  simp only [map_sum, map_smul, hdiag]
  apply Finset.sum_congr rfl
  intro j hj
  rw [diagonal_operator_coordinate]
  simp only [smul_smul]
  rw [mul_comm]

#print axioms similarDiagonal_shift_scalar
#print axioms star_similarDiagonal_eq
#print axioms similarDiagonal_operator_basis_action
#print axioms diagonal_operator_coordinate
#print axioms diagonal_coordinate_inclusion
end SchurFormal.Gaussian
