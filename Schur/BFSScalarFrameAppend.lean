module
public import Schur.BFSFrameAppend
public section
namespace SchurFormal.BFSPhysical
open SchurFormal.Operational SubdivisionValue MultiplyVM
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- A scalar parent needs only the single real diagonal store in the actual controller. -/
theorem scalar_frame_appends {n : ℕ} (memory : ℕ→BinaryFloat) (base : ℕ)
    (frames : List FrameData) (frame : FrameData) (one : BinaryFloat)
    (horder : frame.oldNode.order=1) (hBasis : frame.basis=1)
    (hbound : frame.start+frame.oldNode.order≤n)
    (hbefore : ∀old∈frames,old.start+old.oldNode.order≤frame.start)
    (hFrames : memoryMatrix n base memory=assembleFrames n frames) (hone : realValue one=1) :
    memoryMatrix n base (Function.update memory (address base n frame.start frame.start) one)=
      assembleFrames n (frames++[frame]) := by
  let point : Fin n := ⟨frame.start,by omega⟩
  have hOld : memoryMatrix n base memory point point=0 := by
    rw [hFrames]
    change frameEntry frames frame.start frame.start=0
    exact frameEntry_after frames frame.start frame.start frame.start hbefore le_rfl
  have hStore := scalar_real_store memory base point one hone (by rw [hOld]; rfl)
  funext i j
  change (memoryMatrix n base (Function.update memory (address base n point.val point.val) one)) i j=_
  rw [hStore,assembleFrames_snoc_entry frames frame i j hbefore]
  dsimp only
  have hRegion : (frame.start ≤ i.val ∧ i.val<frame.start+frame.oldNode.order ∧
      frame.start ≤ j.val ∧ j.val<frame.start+frame.oldNode.order) ↔ i=point ∧ j=point := by
    constructor
    · rintro ⟨hloi,hhii,hloj,hhij⟩
      constructor <;> apply Fin.ext
      · change i.val=frame.start
        omega
      · change j.val=frame.start
        omega
    · rintro ⟨rfl,rfl⟩
      change frame.start≤frame.start ∧ frame.start<frame.start+frame.oldNode.order ∧
        frame.start≤frame.start ∧ frame.start<frame.start+frame.oldNode.order
      omega
  by_cases h : i=point ∧ j=point
  · obtain ⟨rfl,rfl⟩ := h
    rw [ite_eq_left (show point=point ∧ point=point from ⟨rfl,rfl⟩),
      dite_eq_left (hRegion.mpr ⟨rfl,rfl⟩),hBasis]
    simp
  · rw [ite_eq_right h,dite_eq_right (by intro hc; exact h (hRegion.mp hc))]
    exact congrFun (congrFun hFrames i) j

end SchurFormal.BFSPhysical
