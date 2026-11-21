module
public import Schur.CheckedNewtonSource
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.ActualSignIteration
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem checkedNewtonStep_output_safe (b : ℕ) {m : ℕ} (R : ℝ)
    (Y Z : Matrix (Fin m) (Fin m) ℂ) (h : checkedNewtonStep b R Y=some Z) :
    matrixMagnitudeSafe R Z := by
  cases hi : guardedInverseQR b R Y with
  | none => simp [checkedNewtonStep,hi] at h
  | some inverse =>
    have hlast : guardedMatrix R (roundMatrix b ((1/2:ℂ) • roundedMatrixAdd b Y inverse))=some Z := by
      simpa [checkedNewtonStep,hi] using h
    have info := guardedMatrix_some_info R _ _ hlast
    rw [info.2]
    exact info.1

theorem checkedNewtonOrbit_succ_first (b : ℕ) {m : ℕ} (R : ℝ)
    (Y : Matrix (Fin m) (Fin m) ℂ) (n : ℕ) (hSafe : matrixMagnitudeSafe R Y) :
    checkedNewtonOrbit b R Y (n+1)=
      (checkedNewtonStep b R Y).bind (fun first=>checkedNewtonOrbit b R first n) := by
  induction n with
  | zero =>
    cases hs : checkedNewtonStep b R Y with
    | none => simp [checkedNewtonOrbit,guardedMatrix,hSafe,hs]
    | some first =>
      have hfirst := checkedNewtonStep_output_safe b R Y first hs
      simp [checkedNewtonOrbit,guardedMatrix,hSafe,hs,hfirst]
  | succ n ih =>
    rw [checkedNewtonOrbit,ih]
    cases hs : checkedNewtonStep b R Y with
    | none => simp [hs]
    | some first =>
      simp only [hs,Option.bind_some]
      rfl

theorem checkedNewtonOrbit_first_some (b : ℕ) {m : ℕ} (R : ℝ)
    (Y Z : Matrix (Fin m) (Fin m) ℂ) (n : ℕ) (hSafe : matrixMagnitudeSafe R Y)
    (h : checkedNewtonOrbit b R Y (n+1)=some Z) :
    ∃first,checkedNewtonStep b R Y=some first ∧ checkedNewtonOrbit b R first n=some Z := by
  rw [checkedNewtonOrbit_succ_first b R Y n hSafe] at h
  cases hs : checkedNewtonStep b R Y with
  | none => simp [hs] at h
  | some first => exact ⟨first,rfl,by simpa only [hs,Option.bind_some] using h⟩

#print axioms checkedNewtonStep_output_safe
#print axioms checkedNewtonOrbit_succ_first
#print axioms checkedNewtonOrbit_first_some
end SchurFormal.CheckedNewtonVM
