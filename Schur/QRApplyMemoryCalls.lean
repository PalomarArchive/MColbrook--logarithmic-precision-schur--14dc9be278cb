module

public import Schur.QRApplyScalarCalls
public import Schur.QRApplyLayout

public section
namespace SchurFormal.QRApplyVM
open SchurFormal.Operational SchurFormal.QRAxpyVM SchurFormal.QRReverseVM
open SchurFormal.CopyVM SchurFormal.MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance applyMemoryLinked_reals (fallback : Fin 401 → ShapeCode applyShape) :
    NeZero (linkedProgram applyShape applyConstants fallback applyBlocks).realRegisters :=
  ⟨by change (16 : ℕ)≠0;decide⟩

theorem apply_axpy_call (fallback : Fin 401 → ShapeCode applyShape)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : ApplyState fallback) (b width w y out : ℕ)
    (hpc : s.pc=250) (hs : s.status=.running) (hp : s.precision=some b)
    (h3 : s.naturals 3=width) (h4 : s.naturals 4=w) (h5 : s.naturals 5=2)
    (h6 : s.naturals 6=y) (h7 : s.naturals 7=2*width)
    (h8 : s.naturals 8=out) (h9 : s.naturals 9=2)
    (hwd : ReverseBuffersDisjoint width w 2 out 2)
    (hyd : ReverseBuffersDisjoint width y (2*width) out 2)
    (hcoeff : (⟨realValue (s.reals 0),realValue (s.reals 1)⟩ : ℂ)=
      2*qrRoundedInner b (axpyBufferVector width s.memory w 2)
        (axpyBufferVector width s.memory y (2*width))) :
    let t := runFrom _ A tape s (25*width+4)
    ApplyCallFrame fallback s t ∧ t.pc=290 ∧
      axpyBufferVector width t.memory out 2=
        qrRoundedReflectorApply b (axpyBufferVector width s.memory w 2)
          (axpyBufferVector width s.memory y (2*width)) ∧
      ∀ a,(∀ j<width,a≠out+2*j ∧ a≠out+2*j+1) → t.memory a=s.memory a := by
  let e := applyAxpyEmbedding fallback
  let u := projectState e.toRegisterEmbedding 0 s
  have he := axpy_entry_return A tape u b width w 2 y (2*width) out 2
    rfl hs hp h3 h4 h5 h6 h7 h8 h9
  have hf := apply_call_transfer fallback e (by decide) (by decide)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    40 0 rfl (fun _ h => h) A tape s (25*width+4) hpc
    ⟨he.1,he.2.1,he.2.2.1.trans hp.symm,he.2.2.2.1⟩
  have hval : axpyBufferVector width (runFrom _ A tape s (25*width+4)).memory out 2=
      qrRoundedReflectorApply b (axpyBufferVector width s.memory w 2)
        (axpyBufferVector width s.memory y (2*width)) := by
    rw [hf.2.2.1]
    exact axpy_entry_reflector A tape u b width w 2 y (2*width) out 2
      rfl hs hp h3 h4 h5 h6 h7 h8 h9 (by decide) hwd hyd hcoeff
  have hmem (a : ℕ) (ha : ∀ j<width,a≠out+2*j ∧ a≠out+2*j+1) :
      (runFrom _ A tape s (25*width+4)).memory a=s.memory a := by
    rw [hf.2.2.1]
    exact axpy_entry_memory_frame A tape u b width w 2 y (2*width) out 2
      rfl hs hp h3 h4 h5 h6 h7 h8 h9 a ha
  exact ⟨hf.1,hf.2.1,hval,hmem⟩

theorem apply_copy_call (fallback : Fin 401 → ShapeCode applyShape)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : ApplyState fallback) (c : Config)
    (hpc : s.pc=320) (hs : s.status=.running)
    (h3 : s.naturals 3=c.rows) (h4 : s.naturals 4=c.cols)
    (h5 : s.naturals 5=c.source) (h6 : s.naturals 6=c.target)
    (h7 : s.naturals 7=c.sourceStride) (h8 : s.naturals 8=c.targetStride)
    (h9 : s.naturals 9=c.sourceRow) (h10 : s.naturals 10=c.sourceCol)
    (h11 : s.naturals 11=c.targetRow) (h12 : s.naturals 12=c.targetCol)
    (hsep : Separated c) (hstride : c.targetCol+c.cols≤c.targetStride) :
    let t := runFrom _ A tape s ((20*c.cols+4)*c.rows+5)
    ApplyCallFrame fallback s t ∧ t.pc=360 ∧
      (∀ i : Fin c.rows,∀ j : Fin c.cols,
        memoryComplex t.memory c.target c.targetStride (c.targetRow+i.val) (c.targetCol+j.val)=
          memoryComplex s.memory c.source c.sourceStride (c.sourceRow+i.val) (c.sourceCol+j.val)) ∧
      ∀ a,CopyOutside c a → t.memory a=s.memory a := by
  let e := applyCopyEmbedding fallback
  let u := projectState e.toRegisterEmbedding 0 s
  have hui : Inputs u c := ⟨hs,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩
  have he := copy_steps A tape u c hui rfl
  have hm := copyAfter_frame u c
  have hfinish :
      (runFrom copyProgram A tape u ((20*c.cols+4)*c.rows+5)).pc=40 ∧
        (runFrom copyProgram A tape u ((20*c.cols+4)*c.rows+5)).status=.running ∧
        (runFrom copyProgram A tape u ((20*c.cols+4)*c.rows+5)).precision=u.precision ∧
        (runFrom copyProgram A tape u ((20*c.cols+4)*c.rows+5)).usedBits=u.usedBits := by
    rw [he]
    exact ⟨hm.1,hm.2.2.2.trans hs,hm.2.1,hm.2.2.1⟩
  have hf := apply_call_transfer fallback e (by decide) (by decide)
    (by intro i;change 0+i.val=i.val;omega) (by intro i;change 0+i.val=i.val;omega)
    40 6 rfl (fun _ h => h) A tape s ((20*c.cols+4)*c.rows+5) hpc hfinish
  have hval (i : Fin c.rows) (j : Fin c.cols) :
      memoryComplex (runFrom _ A tape s ((20*c.cols+4)*c.rows+5)).memory
        c.target c.targetStride (c.targetRow+i.val) (c.targetCol+j.val)=
        memoryComplex s.memory c.source c.sourceStride (c.sourceRow+i.val) (c.sourceCol+j.val) := by
    rw [hf.2.2.1]
    exact copy_program_matrix A tape u c hui rfl hsep hstride i j
  have hmem (a : ℕ) (ha : CopyOutside c a) :
      (runFrom _ A tape s ((20*c.cols+4)*c.rows+5)).memory a=s.memory a := by
    rw [hf.2.2.1]
    exact copy_program_memory_outside A tape u c hui rfl a ha
  exact ⟨hf.1,hf.2.1,hval,hmem⟩

end SchurFormal.QRApplyVM
