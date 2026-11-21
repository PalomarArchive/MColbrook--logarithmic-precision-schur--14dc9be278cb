module

public import Schur.QRApplyOutput

public section
namespace SchurFormal.QRApplyVM
open SchurFormal.Operational SchurFormal.QRAxpyVM SchurFormal.CopyVM SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

structure ApplyKernelReturn (initial current : MachineState applyProgram)
    (b width w y work : ℕ) : Prop where
  context : ApplyContext current b width w y work
  storage : StorageInvariant current
  pc : current.pc=400
  bits : current.usedBits=initial.usedBits
  vector : axpyBufferVector width current.memory y (2*width)=
    qrRoundedReflectorApply b (axpyBufferVector width initial.memory w 2)
      (axpyBufferVector width initial.memory y (2*width))
  memory : ApplyMemoryFrame width y work initial.memory current.memory

theorem apply_copy_finish {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (initial s : MachineState applyProgram) (b width w y work : ℕ)
    (hlayout : ApplyLayout width w y work) (h : ApplyCopyReady initial s b width w y work) :
    ApplyKernelReturn initial (runFrom applyProgram A tape s (24*width+7)) b width w y work := by
  let c := applyCopyConfig width y work
  let q := runFrom applyProgram A tape s (24*width+5)
  have hq := apply_copy_call applyFallback A tape s c h.pc h.context.status
    h.input3 h.input4 h.input5 h.input6 h.input7 h.input8 h.input9 h.input10 h.input11 h.input12
    (apply_copy_separated width w y work hlayout) (by simpa [c,applyCopyConfig] using hlayout.positive)
  have cq := apply_context_call s q b width w y work h.context hq.1
  have iq := runFrom_storageInvariant applyProgram A tape s h.storage (24*width+5)
  have qv : axpyBufferVector width q.memory y (2*width)=
      qrRoundedReflectorApply b (axpyBufferVector width initial.memory w 2)
        (axpyBufferVector width initial.memory y (2*width)) := by
    have hcopy : axpyBufferVector width q.memory y (2*width)=
        axpyBufferVector width s.memory (applyOutBase width work) 2 := by
      ext i
      have hv0 := hq.2.2.1 i (⟨0,by change (0 : ℕ)<1;decide⟩ : Fin c.cols)
      have hv : memoryComplex q.memory y width i.val 0=
          memoryComplex s.memory (applyOutBase width work) 1 i.val 0 := by
        simpa only [c,applyCopyConfig,Nat.zero_add,q,applyProgram] using hv0
      rw [memoryComplex_column_zero,memoryComplex_column_zero] at hv
      simpa [axpyBufferVector,axpyComplexAt,QRReverseVM.reverseComplexAt] using hv
    exact hcopy.trans h.output
  have qframe : ApplyMemoryFrame width y work initial.memory q.memory :=
    applyFrame_of_copy width y work initial.memory s.memory q.memory h.scratch
      (fun a ha => hq.2.2.2 a (apply_copy_outside width y work a ha))
  let r := applyFinish q
  have cr := applyFinish_context q b width w y work cq
  have ir := applyFinish_storage q iq
  have he : runFrom applyProgram A tape s (24*width+7)=r := by
    rw [show 24*width+7=(24*width+5)+2 by omega,Operational.runFrom_add]
    exact applyFinish_steps A tape q hq.2.1 cq.status
  rw [he]
  exact ⟨cr,ir,rfl,hq.1.usedBits.trans h.bits,qv,qframe⟩

end SchurFormal.QRApplyVM
