module

public import Schur.QRApplyLeft

public section
namespace SchurFormal.QRApplyVM
open SchurFormal.Operational SchurFormal.QRReverseVM SchurFormal.QRAxpyVM SchurFormal.MultiplyVM
open scoped ComplexConjugate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

structure ApplyDotReady (initial current : MachineState applyProgram)
    (b width w y work : ℕ) : Prop where
  context : ApplyContext current b width w y work
  storage : StorageInvariant current
  pc : current.pc=130
  bits : current.usedBits=initial.usedBits
  scratch : ScratchFrame width work initial.memory current.memory
  left : ∀ i : Fin width,memoryComplex current.memory work width 0 i.val=
    conj (axpyBufferVector width initial.memory w 2 i.rev)
  right : ∀ i : Fin width,memoryComplex current.memory (applyRightBase width work) width i.val 0=
    axpyBufferVector width initial.memory y (2*width) i.rev
  input0 : current.naturals 0=width
  input3 : current.naturals 3=work
  input4 : current.naturals 4=applyRightBase width work

theorem apply_prepare_right {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (initial s : MachineState applyProgram) (b width w y work : ℕ) (hb : 2≤b)
    (hlayout : ApplyLayout width w y work) (h : ApplyLeftReady initial s b width w y work) :
    ApplyDotReady initial (runFrom applyProgram A tape s (15*width+9)) b width w y work := by
  have hpFits := runFrom_storageFits applyProgram A tape s h.storage 0 b h.context.precision
  have hm := hlayout.positive
  let q := runFrom applyProgram A tape s (15*width+5)
  have hq := apply_reverseY_call applyFallback A tape s b width y (applyRightBase width work) hb
    h.pc h.context.status h.context.precision h.input3 h.input4 h.input5 h.input6 h.input7 h.input8
    (by omega) (apply_reverseY_disjoint width w y work hlayout) (fun j _ => hpFits.2.2 _)
  have cq := apply_context_call s q b width w y work h.context hq.1
  have iq := runFrom_storageInvariant applyProgram A tape s h.storage (15*width+5)
  have qf0 : ScratchFrame width work s.memory q.memory :=
    scratchFrame_of_strided_frame width work (applyRightBase width work) (2*width) s.memory q.memory
      (fun j hj c hc => right_component_inside width work j c hm hj hc) hq.2.2.2
  have qf := scratchFrame_trans width work initial.memory s.memory q.memory h.scratch qf0
  have hsourceY := scratchFrame_y_vector width w y work initial.memory s.memory hlayout h.scratch
  have qright (i : Fin width) :
      memoryComplex q.memory (applyRightBase width work) width i.val 0=
        axpyBufferVector width initial.memory y (2*width) i.rev := by
    have hv : reverseComplexAt q.memory (applyRightBase width work+2*width*i.val)=
        reverseComplexAt s.memory (y+2*width*(width-1-i.val)) := hq.2.2.1 i.val i.isLt
    have hir : width-1-i.val=i.rev.val := by
      change width-1-i.val=width-(i.val+1)
      omega
    rw [memoryComplex_column_zero,hv,hir]
    exact congrArg (fun v : EuclideanSpace ℂ (Fin width) => v i.rev) hsourceY
  have qbefore (a : ℕ) (ha : a<applyRightBase width work) : q.memory a=s.memory a := by
    apply hq.2.2.2 a
    intro j hj
    constructor <;> omega
  have qleft (i : Fin width) : memoryComplex q.memory work width 0 i.val=
      conj (axpyBufferVector width initial.memory w 2 i.rev) := by
    have h0 : work+2*i.val<applyRightBase width work := by
      simpa [applyRightBase] using strided_component_lt_end work 2 width i.val 0 i.isLt (by omega)
    have h1 : work+2*i.val+1<applyRightBase width work := by
      simpa [applyRightBase] using strided_component_lt_end work 2 width i.val 1 i.isLt (by omega)
    have hv : memoryComplex q.memory work width 0 i.val=memoryComplex s.memory work width 0 i.val := by
      rw [memoryComplex_row_zero,memoryComplex_row_zero]
      apply Complex.ext
      · exact congrArg realValue (qbefore _ h0)
      · exact congrArg realValue (qbefore _ h1)
    exact hv.trans (h.left i)
  let r := applyDotStart q
  have cr := applyDotStart_context q b width w y work cq
  have ir := applyDotStart_storage q iq
  have he : runFrom applyProgram A tape s (15*width+9)=r := by
    rw [show 15*width+9=(15*width+5)+4 by omega,Operational.runFrom_add]
    exact applyDotStart_steps A tape q hq.2.1 cq.status cq.zero
  rw [he]
  exact ⟨cr,ir,rfl,hq.1.usedBits.trans h.bits,qf,qleft,qright,
    by simp [r,applyDotStart,cq.order],by simp [r,applyDotStart,cq.workbase],
    by simp [r,applyDotStart,cq.right]⟩

end SchurFormal.QRApplyVM
