module
public import Schur.FrameStorage
public import Schur.IncrementalFrameAssembly
public import Schur.MatrixMultiplyKernel
public section
namespace SchurFormal.BFSPhysical
open SchurFormal.Operational SubdivisionValue CopyVM MultiplyVM
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- Copying a compact local basis adds exactly one diagonal frame to the stored assembly. -/
theorem copied_frame_appends {n : ℕ} (s : MachineState copyProgram) (source target : ℕ)
    (frames : List FrameData) (frame : FrameData)
    (hbound : frame.start+frame.oldNode.order≤n)
    (hbefore : ∀old∈frames,old.start+old.oldNode.order≤frame.start)
    (hsep : Separated (FrameStorage.frameCopyConfig n frame.oldNode.order source target frame.start))
    (hBasis : memoryMatrix frame.oldNode.order source s.memory=frame.basis)
    (hFrames : memoryMatrix n target s.memory=assembleFrames n frames) :
    memoryMatrix n target
      (copyAfter s (FrameStorage.frameCopyConfig n frame.oldNode.order source target frame.start)).memory=
      assembleFrames n (frames++[frame]) := by
  funext i j
  change memoryComplex (copyAfter s
    (FrameStorage.frameCopyConfig n frame.oldNode.order source target frame.start)).memory target n i.val j.val=_
  rw [FrameStorage.copyAfter_frame_block s n frame.oldNode.order source target frame.start
    i.val j.val hbound i.isLt j.isLt hsep,assembleFrames_snoc_entry frames frame i j hbefore]
  split_ifs with h
  · exact congrFun (congrFun hBasis ⟨i.val-frame.start,by omega⟩) ⟨j.val-frame.start,by omega⟩
  · exact congrFun (congrFun hFrames i) j

/-- A real scalar-frame store leaves every imaginary component unchanged. -/
theorem scalar_real_store {n : ℕ} (memory : ℕ→BinaryFloat) (base : ℕ) (point : Fin n)
    (one : BinaryFloat) (hone : realValue one=1)
    (hIm : (memoryMatrix n base memory point point).im=0) :
    memoryMatrix n base (Function.update memory (address base n point.val point.val) one)=
      fun i j=>if i=point ∧ j=point then 1 else memoryMatrix n base memory i j := by
  funext i j
  have hImag : address base n i.val j.val+1≠address base n point.val point.val := by
    intro heq
    have h := address_component_injective j.isLt point.isLt (by decide : (1:ℕ)<2)
      (by decide : (0:ℕ)<2) (by simpa only [Nat.add_zero] using heq)
    omega
  by_cases hPoint : i=point ∧ j=point
  · rcases hPoint with ⟨rfl,rfl⟩
    apply Complex.ext
    · simpa [memoryMatrix,memoryComplex,Function.update_apply] using hone
    · simpa [memoryMatrix,memoryComplex,Function.update_apply,hImag] using hIm
  · have hReal : address base n i.val j.val≠address base n point.val point.val := by
      intro heq
      have h := address_component_injective j.isLt point.isLt (by decide : (0:ℕ)<2)
        (by decide : (0:ℕ)<2) (by simpa only [Nat.add_zero] using heq)
      exact hPoint ⟨Fin.ext h.1,Fin.ext h.2.1⟩
    apply Complex.ext <;> simp [memoryMatrix,memoryComplex,Function.update_apply,hPoint,hReal,hImag]

end SchurFormal.BFSPhysical
