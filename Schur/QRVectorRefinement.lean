module

public import Schur.QRAxpyMemory
public import Schur.ExactRepresentation

public section
namespace SchurFormal.QRAxpyVM
open SchurFormal.Operational SchurFormal.QRReverseVM
open WithLp
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def axpyBufferVector (width : ℕ)
    (memory : ℕ → BinaryFloat) (base stride : ℕ) : EuclideanSpace ℂ (Fin width) :=
  toLp 2 (fun j => axpyComplexAt memory base stride j.val)

theorem roundComplex_stored_exact (b : ℕ) (hb : 2≤b) (x y : BinaryFloat)
    (hx : fitsPrecision b x) (hy : fitsPrecision b y) :
    roundComplex b (⟨realValue x,realValue y⟩ : ℂ)=
      (⟨realValue x,realValue y⟩ : ℂ) := by
  apply Complex.ext
  · exact roundBits_exact_representable b hb x hx
  · exact roundBits_exact_representable b hb y hy

theorem roundComplexMul_zero_right (b : ℕ) (z : ℂ) : roundComplexMul b z 0=0 := by
  apply Complex.ext <;> simp [roundComplexMul,roundComplex,roundBits,realValue,floatZero]

theorem axpy_entry_vector {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState axpyProgram) (b width wb ws yb ys ob os : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hwb : s.naturals 4=wb) (hws : s.naturals 5=ws)
    (hyb : s.naturals 6=yb) (hys : s.naturals 7=ys)
    (hob : s.naturals 8=ob) (hoss : s.naturals 9=os)
    (hos : 2≤os) (hwd : ReverseBuffersDisjoint width wb ws ob os)
    (hyd : ReverseBuffersDisjoint width yb ys ob os) :
    axpyBufferVector width (runFrom axpyProgram A tape s (25*width+4)).memory ob os =
      qrRoundVector b (axpyBufferVector width s.memory yb ys -
        qrRoundedVectorMul b (axpyBufferVector width s.memory wb ws)
          (⟨realValue (s.reals 0),realValue (s.reals 1)⟩ : ℂ)) := by
  ext j
  exact axpy_entry_value A tape s b width wb ws yb ys ob os
    hpc hs hp hw hwb hws hyb hys hob hoss hos hwd hyd j.val j.isLt

theorem axpy_entry_reflector {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState axpyProgram) (b width wb ws yb ys ob os : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hwb : s.naturals 4=wb) (hws : s.naturals 5=ws)
    (hyb : s.naturals 6=yb) (hys : s.naturals 7=ys)
    (hob : s.naturals 8=ob) (hoss : s.naturals 9=os)
    (hos : 2≤os) (hwd : ReverseBuffersDisjoint width wb ws ob os)
    (hyd : ReverseBuffersDisjoint width yb ys ob os)
    (hc : (⟨realValue (s.reals 0),realValue (s.reals 1)⟩ : ℂ)=
      2*qrRoundedInner b (axpyBufferVector width s.memory wb ws)
        (axpyBufferVector width s.memory yb ys)) :
    axpyBufferVector width (runFrom axpyProgram A tape s (25*width+4)).memory ob os =
      qrRoundedReflectorApply b (axpyBufferVector width s.memory wb ws)
        (axpyBufferVector width s.memory yb ys) := by
  have hv := axpy_entry_vector A tape s b width wb ws yb ys ob os
    hpc hs hp hw hwb hws hyb hys hob hoss hos hwd hyd
  rw [hc] at hv
  exact hv

theorem axpy_entry_copy {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState axpyProgram) (b width wb ws yb ys ob os : ℕ) (hb : 2≤b)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hwb : s.naturals 4=wb) (hws : s.naturals 5=ws)
    (hyb : s.naturals 6=yb) (hys : s.naturals 7=ys)
    (hob : s.naturals 8=ob) (hoss : s.naturals 9=os)
    (hos : 2≤os) (hwd : ReverseBuffersDisjoint width wb ws ob os)
    (hyd : ReverseBuffersDisjoint width yb ys ob os)
    (h0 : realValue (s.reals 0)=0) (h1 : realValue (s.reals 1)=0)
    (hfit : ∀ j<width, fitsPrecision b (s.memory (yb+ys*j)) ∧
      fitsPrecision b (s.memory (yb+ys*j+1))) :
    axpyBufferVector width (runFrom axpyProgram A tape s (25*width+4)).memory ob os =
      axpyBufferVector width s.memory yb ys := by
  have hc : (⟨realValue (s.reals 0),realValue (s.reals 1)⟩ : ℂ)=0 :=
    Complex.ext h0 h1
  ext j
  have hv := axpy_entry_value A tape s b width wb ws yb ys ob os
    hpc hs hp hw hwb hws hyb hys hob hoss hos hwd hyd j.val j.isLt
  rw [hc,roundComplexMul_zero_right,sub_zero] at hv
  exact hv.trans (roundComplex_stored_exact b hb _ _ (hfit j.val j.isLt).1 (hfit j.val j.isLt).2)

end SchurFormal.QRAxpyVM
