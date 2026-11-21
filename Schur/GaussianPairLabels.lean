module

public import Schur.GaussianEigenpairFrame

public section
namespace SchurFormal.Gaussian
open SchurFormal.MatrixNewton
set_option backward.isDefEq.respectTransparency false

@[expose] def twoLabelEmbedding {n : ℕ} (i j : Fin n) (hij : i ≠ j) : Fin 2 ↪ Fin n where
  toFun k := Fin.cases i (fun _ => j) k
  inj' := by
    intro a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hij h).elim
    · exact (hij h.symm).elim
    · rfl

theorem twoLabelEmbedding_zero {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    twoLabelEmbedding i j hij 0 = i := rfl

theorem twoLabelEmbedding_one {n : ℕ} (i j : Fin n) (hij : i ≠ j) :
    twoLabelEmbedding i j hij 1 = j := rfl

theorem close_eigenpair_left_frame {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ)
    (i j : Fin n) (hij : i ≠ j) (z : ℂ) (r t : ℝ) (hr : 0 ≤ r)
    (hi : ‖lam i - z‖ ≤ r) (hj : ‖lam j - z‖ ≤ r)
    (hcondition : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm (V : Matrix (Fin n) (Fin n) ℂ)⁻¹ ≤ t) :
    ∃ U : DetectorSpace →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n),
      ‖(Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
        (similarDiagonal V lam - z • 1)).adjoint.comp U.toContinuousLinearMap‖ ≤ t * r := by
  apply close_labels_left_frame_of_condition V lam (twoLabelEmbedding i j hij)
    z r t hr ?_ hcondition
  intro k
  fin_cases k
  · exact hi
  · exact hj

#print axioms twoLabelEmbedding_zero
#print axioms twoLabelEmbedding_one
#print axioms close_eigenpair_left_frame
end SchurFormal.Gaussian
