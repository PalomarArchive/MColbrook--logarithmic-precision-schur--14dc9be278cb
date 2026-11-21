module
public import Schur.CheckedSignIteration
public import Schur.MagnitudeSymmetry
public section
namespace SchurFormal.CheckedNewtonVM
open SchurFormal.ActualSignIteration
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

theorem guardedMatrix_some_info {m : ℕ} (R : ℝ)
    (A X : Matrix (Fin m) (Fin m) ℂ) (h : guardedMatrix R A=some X) :
    matrixMagnitudeSafe R A ∧ X=A := by
  by_cases hs : matrixMagnitudeSafe R A
  · exact ⟨hs,by simpa [guardedMatrix,hs,eq_comm] using h⟩
  · simp [guardedMatrix,hs] at h

theorem inverseQRChecked_some_info (b : ℕ) (hb : 2 ≤ b) {m : ℕ}
    (hsmall : (m:ℝ)*roundingUnit b ≤ 1/128)
    (Y X : Matrix (Fin m) (Fin m) ℂ) (h : inverseQRChecked b Y=some X) :
    X=inverseQR b Y ∧ ∀i:Fin m,qrRoundedAbsSq b (qrHouseholderR b Y i i) ≠ 0 := by
  simp only [inverseQRChecked,qrHouseholderCheckedStates_eq b hb hsmall,Option.bind_some] at h
  change (if ∀i:Fin m,qrRoundedAbsSq b (qrHouseholderR b Y i i) ≠ 0
    then some (inverseQR b Y) else none)=some X at h
  split_ifs at h with hd
  · exact ⟨(Option.some.inj h).symm,hd⟩

theorem leftTransform_magnitude_iff (b : ℕ) {m : ℕ} (R : ℝ)
    (Y : Matrix (Fin m) (Fin m) ℂ) :
    matrixMagnitudeSafe R ((qrHouseholderStates b Y m).2) ↔
      matrixMagnitudeSafe R (qrHouseholderQ b Y) := by
  simpa only [qrHouseholderQ] using
    (matrixMagnitudeSafe_conjTranspose_iff R ((qrHouseholderStates b Y m).2)).symm

theorem guardedInverse_some_info (b : ℕ) (hb : 2 ≤ b) {m : ℕ}
    (hsmall : (m:ℝ)*roundingUnit b ≤ 1/128) (R : ℝ)
    (Y X : Matrix (Fin m) (Fin m) ℂ) (h : guardedInverseQR b R Y=some X) :
    X=inverseQR b Y ∧
      (∀i:Fin m,qrRoundedAbsSq b (qrHouseholderR b Y i i) ≠ 0) ∧
      matrixMagnitudeSafe R (qrHouseholderQ b Y) ∧
      matrixMagnitudeSafe R (qrHouseholderR b Y) ∧
      matrixMagnitudeSafe R (inverseQR b Y) := by
  cases hi : inverseQRChecked b Y with
  | none => simp [guardedInverseQR,hi] at h
  | some inverse =>
    have hinv := inverseQRChecked_some_info b hb hsmall Y inverse hi
    cases hq : guardedMatrix R (qrHouseholderQ b Y) with
    | none => simp [guardedInverseQR,hi,hq] at h
    | some Q =>
      cases hr : guardedMatrix R (qrHouseholderR b Y) with
      | none => simp [guardedInverseQR,hi,hq,hr] at h
      | some T =>
        have hlast : guardedMatrix R inverse=some X := by
          simpa [guardedInverseQR,hi,hq,hr] using h
        have info := guardedMatrix_some_info R inverse X hlast
        refine ⟨info.2.trans hinv.1,hinv.2,(guardedMatrix_some_info R _ _ hq).1,
          (guardedMatrix_some_info R _ _ hr).1,?_⟩
        simpa only [hinv.1] using info.1

theorem checkedNewtonStep_some_info (b : ℕ) (hb : 2 ≤ b) {m : ℕ}
    (hsmall : (m:ℝ)*roundingUnit b ≤ 1/128) (R : ℝ)
    (Y Z : Matrix (Fin m) (Fin m) ℂ) (h : checkedNewtonStep b R Y=some Z) :
    Z=roundedNewtonStep b Y ∧
      (∀i:Fin m,qrRoundedAbsSq b (qrHouseholderR b Y i i) ≠ 0) ∧
      matrixMagnitudeSafe R (qrHouseholderQ b Y) ∧
      matrixMagnitudeSafe R (qrHouseholderR b Y) ∧
      matrixMagnitudeSafe R (inverseQR b Y) ∧
      matrixMagnitudeSafe R (roundedNewtonStep b Y) := by
  cases hi : guardedInverseQR b R Y with
  | none => simp [checkedNewtonStep,hi] at h
  | some inverse =>
    have hInv := guardedInverse_some_info b hb hsmall R Y inverse hi
    have hlast : guardedMatrix R (roundMatrix b ((1/2:ℂ) • roundedMatrixAdd b Y inverse))=some Z := by
      simpa [checkedNewtonStep,hi] using h
    have info := guardedMatrix_some_info R _ _ hlast
    refine ⟨?_,hInv.2.1,hInv.2.2.1,hInv.2.2.2.1,hInv.2.2.2.2,?_⟩
    · simpa only [hInv.1,roundedNewtonStep] using info.2
    · simpa only [hInv.1,roundedNewtonStep] using info.1

theorem checkedNewtonOrbit_succ_some_info (b : ℕ) {m : ℕ} (R : ℝ)
    (Y Z : Matrix (Fin m) (Fin m) ℂ) (j : ℕ)
    (h : checkedNewtonOrbit b R Y (j+1)=some Z) :
    ∃previous,checkedNewtonOrbit b R Y j=some previous ∧ checkedNewtonStep b R previous=some Z := by
  cases hp : checkedNewtonOrbit b R Y j with
  | none => simp [checkedNewtonOrbit,hp] at h
  | some previous => exact ⟨previous,rfl,by simpa only [checkedNewtonOrbit,hp,Option.bind_some] using h⟩

#print axioms guardedMatrix_some_info
#print axioms inverseQRChecked_some_info
#print axioms leftTransform_magnitude_iff
#print axioms guardedInverse_some_info
#print axioms checkedNewtonStep_some_info
#print axioms checkedNewtonOrbit_succ_some_info
end SchurFormal.CheckedNewtonVM
