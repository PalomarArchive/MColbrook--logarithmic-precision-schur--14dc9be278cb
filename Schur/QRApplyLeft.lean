module

public import Schur.QRApplyControlFrames

public section
namespace SchurFormal.QRApplyVM
open SchurFormal.Operational SchurFormal.QRReverseVM SchurFormal.QRAxpyVM SchurFormal.MultiplyVM
open scoped ComplexConjugate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

structure ApplyLeftReady (initial current : MachineState applyProgram)
    (b width w y work : ℕ) : Prop where
  context : ApplyContext current b width w y work
  storage : StorageInvariant current
  pc : current.pc=70
  bits : current.usedBits=initial.usedBits
  scratch : ScratchFrame width work initial.memory current.memory
  left : ∀ i : Fin width,memoryComplex current.memory work width 0 i.val=
    conj (axpyBufferVector width initial.memory w 2 i.rev)
  input3 : current.naturals 3=width
  input4 : current.naturals 4=y
  input5 : current.naturals 5=2*width
  input6 : current.naturals 6=applyRightBase width work
  input7 : current.naturals 7=2*width
  input8 : current.naturals 8=0

theorem apply_prepare_left {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState applyProgram) (b width w y work : ℕ) (hb : 2≤b)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 32=width) (hw : s.naturals 33=w)
    (hy : s.naturals 34=y) (hwork : s.naturals 35=work)
    (hlayout : ApplyLayout width w y work) (hstorage : StorageInvariant s) :
    ApplyLeftReady s (runFrom applyProgram A tape s (16*width+26)) b width w y work := by
  let p := applyInitialize s
  have cp := apply_initialize_context s b width w y work hs hp hm hw hy hwork
  have ip := applyInitialize_storage s hstorage
  have pf := runFrom_storageFits applyProgram A tape p ip 0 b cp.precision
  have p3 : p.naturals 3=width := by simp [p,applyInitialize,hm]
  have p4 : p.naturals 4=w := by simp [p,applyInitialize,hw]
  have p5 : p.naturals 5=2 := by simp [p,applyInitialize]
  have p6 : p.naturals 6=work := by simp [p,applyInitialize,hwork]
  have p7 : p.naturals 7=2 := by simp [p,applyInitialize]
  have p8 : p.naturals 8=1 := by simp [p,applyInitialize]
  let q := runFrom applyProgram A tape p (16*width+5)
  have hq := apply_reverseW_call applyFallback A tape p b width w work hb
    rfl cp.status cp.precision p3 p4 p5 p6 p7 p8 (by decide)
    (apply_reverseW_disjoint width w y work hlayout) (fun j _ => pf.2.2 _)
  have cq := apply_context_call p q b width w y work cp hq.1
  have iq := runFrom_storageInvariant applyProgram A tape p ip (16*width+5)
  have qf : ScratchFrame width work s.memory q.memory :=
    scratchFrame_of_strided_frame width work work 2 p.memory q.memory
      (fun j hj c hc => left_component_inside width work j c hj hc) hq.2.2.2
  have qleft (i : Fin width) : memoryComplex q.memory work width 0 i.val=
      conj (axpyBufferVector width s.memory w 2 i.rev) := by
    have hv : reverseComplexAt q.memory (work+2*i.val)=
        star (reverseComplexAt s.memory (w+2*(width-1-i.val))) := hq.2.2.1 i.val i.isLt
    have hir : width-1-i.val=i.rev.val := by
      change width-1-i.val=width-(i.val+1)
      omega
    rw [memoryComplex_row_zero,hv,hir]
    rfl
  let r := applyYStart q
  have cr := applyYStart_context q b width w y work cq
  have ir := applyYStart_storage q iq
  have he : runFrom applyProgram A tape s (16*width+26)=r := by
    rw [show 16*width+26=14+(16*width+5+7) by omega,Operational.runFrom_add,
      apply_initialize_steps A tape s hpc hs,Operational.runFrom_add]
    exact applyYStart_steps A tape q hq.2.1 cq.status cq.zero
  rw [he]
  exact ⟨cr,ir,rfl,hq.1.usedBits,qf,qleft,
    by simp [r,applyYStart,cq.order],by simp [r,applyYStart,cq.ybase],
    by simp [r,applyYStart,cq.stride],by simp [r,applyYStart,cq.right],
    by simp [r,applyYStart,cq.stride],by simp [r,applyYStart]⟩

end SchurFormal.QRApplyVM
