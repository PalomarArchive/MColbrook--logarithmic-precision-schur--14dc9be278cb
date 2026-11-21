module

public import Schur.QRApplyCoefficient
public import Schur.QRApplyMemoryCalls

public section
namespace SchurFormal.QRApplyVM
open SchurFormal.Operational SchurFormal.QRAxpyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

structure ApplyCopyReady (initial current : MachineState applyProgram)
    (b width w y work : ℕ) : Prop where
  context : ApplyContext current b width w y work
  storage : StorageInvariant current
  pc : current.pc=320
  bits : current.usedBits=initial.usedBits
  scratch : ScratchFrame width work initial.memory current.memory
  output : axpyBufferVector width current.memory (applyOutBase width work) 2=
    qrRoundedReflectorApply b (axpyBufferVector width initial.memory w 2)
      (axpyBufferVector width initial.memory y (2*width))
  input3 : current.naturals 3=width
  input4 : current.naturals 4=1
  input5 : current.naturals 5=applyOutBase width work
  input6 : current.naturals 6=y
  input7 : current.naturals 7=1
  input8 : current.naturals 8=width
  input9 : current.naturals 9=0
  input10 : current.naturals 10=0
  input11 : current.naturals 11=0
  input12 : current.naturals 12=0

theorem apply_prepare_copy {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (initial s : MachineState applyProgram) (b width w y work : ℕ)
    (hlayout : ApplyLayout width w y work) (h : ApplyAxpyReady initial s b width w y work) :
    ApplyCopyReady initial (runFrom applyProgram A tape s (25*width+15)) b width w y work := by
  have hw := scratchFrame_w_vector width w y work initial.memory s.memory hlayout h.scratch
  have hy := scratchFrame_y_vector width w y work initial.memory s.memory hlayout h.scratch
  have hcoeff : (⟨realValue (s.reals 0),realValue (s.reals 1)⟩ : ℂ)=
      2*qrRoundedInner b (axpyBufferVector width s.memory w 2)
        (axpyBufferVector width s.memory y (2*width)) := by
    rw [hw,hy]
    exact h.coefficient
  let q := runFrom applyProgram A tape s (25*width+4)
  have hq := apply_axpy_call applyFallback A tape s b width w y (applyOutBase width work)
    h.pc h.context.status h.context.precision h.input3 h.input4 h.input5 h.input6 h.input7 h.input8 h.input9
    (apply_axpyW_disjoint width w y work hlayout) (apply_axpyY_disjoint width w y work hlayout) hcoeff
  have cq := apply_context_call s q b width w y work h.context hq.1
  have iq := runFrom_storageInvariant applyProgram A tape s h.storage (25*width+4)
  have qf0 : ScratchFrame width work s.memory q.memory :=
    scratchFrame_of_strided_frame width work (applyOutBase width work) 2 s.memory q.memory
      (fun j hj c hc => out_component_inside width work j c hj hc) hq.2.2.2
  have qf := scratchFrame_trans width work initial.memory s.memory q.memory h.scratch qf0
  have qv : axpyBufferVector width q.memory (applyOutBase width work) 2=
      qrRoundedReflectorApply b (axpyBufferVector width initial.memory w 2)
        (axpyBufferVector width initial.memory y (2*width)) := by
    have hv : axpyBufferVector width q.memory (applyOutBase width work) 2=
        qrRoundedReflectorApply b (axpyBufferVector width s.memory w 2)
          (axpyBufferVector width s.memory y (2*width)) := hq.2.2.1
    rw [hw,hy] at hv
    exact hv
  let r := applyCopyStart q
  have cr := applyCopyStart_context q b width w y work cq
  have ir := applyCopyStart_storage q iq
  have he : runFrom applyProgram A tape s (25*width+15)=r := by
    rw [show 25*width+15=(25*width+4)+11 by omega,Operational.runFrom_add]
    exact applyCopyStart_steps A tape q hq.2.1 cq.status cq.zero
  rw [he]
  exact ⟨cr,ir,rfl,hq.1.usedBits.trans h.bits,qf,qv,
    by simp [r,applyCopyStart,cq.order],by simp [r,applyCopyStart,cq.one],
    by simp [r,applyCopyStart,cq.out],by simp [r,applyCopyStart,cq.ybase],
    by simp [r,applyCopyStart,cq.one],by simp [r,applyCopyStart,cq.order],
    by simp [r,applyCopyStart],by simp [r,applyCopyStart],
    by simp [r,applyCopyStart],by simp [r,applyCopyStart]⟩

end SchurFormal.QRApplyVM
