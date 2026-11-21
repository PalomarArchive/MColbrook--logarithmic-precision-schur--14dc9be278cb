module
public import Schur.MagnitudeGuard
public section
namespace SchurFormal
set_option autoImplicit false

theorem matrixMagnitudeSafe_conjTranspose_iff {m:ℕ} (R:ℝ)
    (A:Matrix (Fin m) (Fin m) ℂ) :
    matrixMagnitudeSafe R A.conjTranspose ↔ matrixMagnitudeSafe R A := by
  constructor
  · intro h i j
    simpa [Matrix.conjTranspose] using h j i
  · intro h i j
    simpa [Matrix.conjTranspose] using h j i

theorem guardedMatrix_conjTranspose_success_iff {m:ℕ} (R:ℝ)
    (A:Matrix (Fin m) (Fin m) ℂ) :
    guardedMatrix R A.conjTranspose=some A.conjTranspose ↔ guardedMatrix R A=some A := by
  classical
  simp [guardedMatrix,matrixMagnitudeSafe_conjTranspose_iff]

#print axioms matrixMagnitudeSafe_conjTranspose_iff
#print axioms guardedMatrix_conjTranspose_success_iff
end SchurFormal
