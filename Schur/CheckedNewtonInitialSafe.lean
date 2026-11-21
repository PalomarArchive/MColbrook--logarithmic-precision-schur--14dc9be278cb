module
public import Schur.CheckedNewtonSourceOrbit
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.ActualSignIteration
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem checkedNewtonOrbit_initial_safe (b : ℕ) {m : ℕ} (R : ℝ)
    (Y Z : Matrix (Fin m) (Fin m) ℂ) (N : ℕ)
    (h : checkedNewtonOrbit b R Y N=some Z) : matrixMagnitudeSafe R Y := by
  induction N generalizing Z with
  | zero => exact (guardedMatrix_some_info R Y Z h).1
  | succ N ih =>
    obtain ⟨previous,hp,hs⟩ := checkedNewtonOrbit_succ_some_info b R Y Z N h
    exact ih previous hp

#print axioms checkedNewtonOrbit_initial_safe
end SchurFormal.CheckedNewtonVM
