module

public import Schur.GaussianFrameCompletion
public import Schur.GaussianRowSplit
public import Schur.GaussianTwoRows
public import Schur.GaussianRows

/-! Literal first-two-row coordinates and affine matrix action after splitting
the actual Gaussian row array. -/

public section
namespace SchurFormal.Gaussian
open SchurFormal.MatrixCompression SchurFormal.EigenvectorConstruction
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def firstTwoEmbedding (m : ℕ) : Fin 2 ↪ Fin (2 + m) where
  toFun j := j.castAdd m
  inj' := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun x : Fin (2 + m) => x.val) h

theorem firstTwoInclusion_head (m : ℕ) (v : DetectorSpace) (j : Fin 2) :
    (coordinateInclusionIsometry (firstTwoEmbedding m) v).ofLp (j.castAdd m) =
      v.ofLp j := by
  have h := congrArg
    (fun F : DetectorSpace →L[ℂ] DetectorSpace => F v)
      (coordinateRestriction_comp_adjoint (firstTwoEmbedding m))
  have h' := congrArg (fun x : DetectorSpace => x.ofLp j) h
  exact h'

theorem firstTwoInclusion_tail (m : ℕ) (v : DetectorSpace) (k : Fin m) :
    (coordinateInclusionIsometry (firstTwoEmbedding m) v).ofLp (k.natAdd 2) = 0 := by
  change ((coordinateRestriction (firstTwoEmbedding m)).adjoint v).ofLp (k.natAdd 2) = 0
  rw [coordinateRestriction_adjoint_apply, euclidean_sum_apply]
  apply Finset.sum_eq_zero
  intro j hj
  have hne : k.natAdd 2 ≠ j.castAdd m := by
    intro h
    have hv := congrArg Fin.val h
    change 2 + k.val = j.val at hv
    omega
  simp [PiLp.smul_apply, coordinateVector, firstTwoEmbedding, hne]

theorem matrixFromRows_operator_coordinate {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma : ℝ)
    (rows : Fin n → EuclideanSpace ℂ (Fin n)) (x : EuclideanSpace ℂ (Fin n)) (i : Fin n) :
    (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (matrixFromRows A sigma rows) x).ofLp i =
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) A x).ofLp i +
        (sigma : ℂ) * ∑ j : Fin n, (rows i).ofLp j * x.ofLp j := by
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM]
  simp [matrixFromRows, Matrix.mulVec, dotProduct, add_mul, Finset.sum_add_distrib,
    Finset.mul_sum, mul_assoc]

@[expose] noncomputable def zeroHeadRows (m : ℕ)
    (tail : Fin m → EuclideanSpace ℂ (Fin (2 + m))) :
    Fin (2 + m) → EuclideanSpace ℂ (Fin (2 + m)) :=
  (firstTwoRowsEquiv m (2 + m)).symm (fun _ => 0, tail)

theorem splitRows_operator {m : ℕ}
    (A : Matrix (Fin (2 + m)) (Fin (2 + m)) ℂ) (sigma : ℝ)
    (head : Fin 2 → EuclideanSpace ℂ (Fin (2 + m)))
    (tail : Fin m → EuclideanSpace ℂ (Fin (2 + m)))
    (x : EuclideanSpace ℂ (Fin (2 + m))) :
    Matrix.toEuclideanCLM (n := Fin (2 + m)) (𝕜 := ℂ)
      (matrixFromRows A sigma ((firstTwoRowsEquiv m (2 + m)).symm (head, tail))) x =
    Matrix.toEuclideanCLM (n := Fin (2 + m)) (𝕜 := ℂ)
      (matrixFromRows A sigma (zeroHeadRows m tail)) x +
        coordinateInclusionIsometry (firstTwoEmbedding m)
          ((sigma : ℂ) • twoRowsCLM head x) := by
  apply WithLp.ofLp_injective
  funext i
  refine Fin.addCases (fun j => ?_) (fun k => ?_) i
  · rw [PiLp.add_apply, matrixFromRows_operator_coordinate, matrixFromRows_operator_coordinate,
      firstTwoInclusion_head]
    simp [firstTwoRowsEquiv, zeroHeadRows, twoRowsCLM_coordinate]
  · rw [PiLp.add_apply, matrixFromRows_operator_coordinate, matrixFromRows_operator_coordinate,
      firstTwoInclusion_tail]
    simp [firstTwoRowsEquiv, zeroHeadRows]

#print axioms firstTwoInclusion_head
#print axioms firstTwoInclusion_tail
#print axioms matrixFromRows_operator_coordinate
#print axioms splitRows_operator
end SchurFormal.Gaussian
