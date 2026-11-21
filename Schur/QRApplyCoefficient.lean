module

public import Schur.QRApplyRight

public section
namespace SchurFormal.QRApplyVM
open SchurFormal.Operational SchurFormal.QRAxpyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

structure ApplyAxpyReady (initial current : MachineState applyProgram)
    (b width w y work : ℕ) : Prop where
  context : ApplyContext current b width w y work
  storage : StorageInvariant current
  pc : current.pc=250
  bits : current.usedBits=initial.usedBits
  scratch : ScratchFrame width work initial.memory current.memory
  coefficient : (⟨realValue (current.reals 0),realValue (current.reals 1)⟩ : ℂ)=
    2*qrRoundedInner b (axpyBufferVector width initial.memory w 2)
      (axpyBufferVector width initial.memory y (2*width))
  input3 : current.naturals 3=width
  input4 : current.naturals 4=w
  input5 : current.naturals 5=2
  input6 : current.naturals 6=y
  input7 : current.naturals 7=2*width
  input8 : current.naturals 8=applyOutBase width work
  input9 : current.naturals 9=2

theorem apply_prepare_axpy {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (initial s : MachineState applyProgram) (b width w y work : ℕ) (hb : 2≤b)
    (h : ApplyDotReady initial s b width w y work) :
    ApplyAxpyReady initial (runFrom applyProgram A tape s (24*width+21)) b width w y work := by
  let q := runFrom applyProgram A tape s (24*width+9)
  have hq := apply_dot_call applyFallback A tape s b width work (applyRightBase width work)
    (axpyBufferVector width initial.memory w 2) (axpyBufferVector width initial.memory y (2*width))
    h.pc h.context.status h.context.precision h.input0 h.input3 h.input4 h.left h.right
  have cq := apply_context_call s q b width w y work h.context hq.1
  have iq := runFrom_storageInvariant applyProgram A tape s h.storage (24*width+9)
  have qm : q.memory=s.memory := hq.2.2.1
  have qv : (⟨realValue (q.reals 10),realValue (q.reals 11)⟩ : ℂ)=
      qrRoundedInner b (axpyBufferVector width initial.memory w 2)
        (axpyBufferVector width initial.memory y (2*width)) := hq.2.2.2
  let p := applyCoefficientStart q
  have cp := applyCoefficientStart_context q b width w y work cq
  have ip := applyCoefficientStart_storage q iq
  have pf := runFrom_storageFits applyProgram A tape p ip 0 b cp.precision
  let r := runFrom applyProgram A tape p 2
  have hr := apply_coefficient_call applyFallback A tape p b hb rfl cp.status cp.precision
    (pf.2.1 10) (pf.2.1 11)
  have cr := apply_context_call p r b width w y work cp hr.1
  have ir := runFrom_storageInvariant applyProgram A tape p ip 2
  have rm : r.memory=s.memory := hr.2.2.1.trans qm
  have rv : (⟨realValue (r.reals 0),realValue (r.reals 1)⟩ : ℂ)=
      2*qrRoundedInner b (axpyBufferVector width initial.memory w 2)
        (axpyBufferVector width initial.memory y (2*width)) := by
    have hc : (⟨realValue (r.reals 0),realValue (r.reals 1)⟩ : ℂ)=
        2*(⟨realValue (q.reals 10),realValue (q.reals 11)⟩ : ℂ) := hr.2.2.2
    exact hc.trans (congrArg (fun z : ℂ => 2*z) qv)
  let t := applyAxpyStart r
  have ct := applyAxpyStart_context r b width w y work cr
  have it := applyAxpyStart_storage r ir
  have tf : ScratchFrame width work initial.memory t.memory := by
    change ScratchFrame width work initial.memory r.memory
    rw [rm]
    exact h.scratch
  have he : runFrom applyProgram A tape s (24*width+21)=t := by
    rw [show 24*width+21=(24*width+9)+(2+(2+8)) by omega,Operational.runFrom_add,Operational.runFrom_add,
      applyCoefficientStart_steps A tape q hq.2.1 cq.status,Operational.runFrom_add]
    exact applyAxpyStart_steps A tape r hr.2.1 cr.status cr.zero
  rw [he]
  exact ⟨ct,it,rfl,hr.1.usedBits.trans (hq.1.usedBits.trans h.bits),tf,rv,
    by simp [t,applyAxpyStart,cr.order],by simp [t,applyAxpyStart,cr.wbase],
    by simp [t,applyAxpyStart,cr.two],by simp [t,applyAxpyStart,cr.ybase],
    by simp [t,applyAxpyStart,cr.stride],by simp [t,applyAxpyStart,cr.out],
    by simp [t,applyAxpyStart,cr.two]⟩

end SchurFormal.QRApplyVM
