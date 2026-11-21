module
public import Schur.LocalSplitValue
public section
namespace SchurFormal.SubdivisionValue
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem roundedDot_zero_right (b : ℕ) (xs : List (ℂ × ℂ))
    (hzero : ∀ p ∈ xs, p.2 = 0) : roundedDot b xs=0 := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    have hp : p.2=0 := hzero p (by simp)
    have ht : roundedDot b xs=0 := ih (fun q hq=>hzero q (by simp [hq]))
    simp [roundedDot,ht,hp,roundComplexMul,roundComplexAdd,roundComplex,
      roundBits,realValue,floatZero]
    rfl

theorem roundedMatrixMul_zero_column (b : ℕ) {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℂ) (j : Fin m) (hzero : ∀k,B k j=0) :
    ∀i,roundedMatrixMul b A B i j=0 := by
  intro i
  unfold roundedMatrixMul
  apply roundedDot_zero_right
  intro p hp
  obtain ⟨k,hk⟩ := List.mem_ofFn.mp hp
  rw [←hk]
  exact hzero k

theorem paddedRangeProduct_eq_full (b : ℕ) {m r : ℕ} (hr : r ≤ m)
    (P : Matrix (Fin m) (Fin m) ℂ) (O : Matrix (Fin m) (Fin r) ℂ) :
    qrPadToSquare hr (qrThinColumns hr (roundedMatrixMul b P (qrPadToSquare hr O)))=
      roundedMatrixMul b P (qrPadToSquare hr O) := by
  funext i j
  by_cases hj : j.val < r
  · simp [qrPadToSquare,hj,qrThinColumns,Fin.castLE]
  · have hzero : ∀k,qrPadToSquare hr O k j=0 := by intro k;simp [qrPadToSquare,hj]
    have hp := roundedMatrixMul_zero_column b P (qrPadToSquare hr O) j hzero i
    simpa [qrPadToSquare,hj] using hp.symm

#print axioms roundedDot_zero_right
#print axioms roundedMatrixMul_zero_column
#print axioms paddedRangeProduct_eq_full
end SchurFormal.SubdivisionValue
