module

public import Schur.QRAxpyExecution
public import Schur.QRReverseMemory

public section
namespace SchurFormal.QRAxpyVM
open SchurFormal.Operational
open SchurFormal.QRReverseVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem axpy_after_memory_frame (s : MachineState axpyProgram)
    (b wb ws yb ys ob os k a : ℕ)
    (ha : ∀ j<k,a≠ob+os*j ∧ a≠ob+os*j+1) :
    (axpyAfter b wb ws yb ys ob os 0 s k).memory a=s.memory a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk := ha k (by omega)
    have hp := ih (fun j hj => ha j (by omega))
    simpa [axpyAfter,axpyIteration,hk.1,hk.2] using hp

theorem axpy_after_source (s : MachineState axpyProgram)
    (b width wb ws yb ys ob os k sb ss i c : ℕ)
    (hk : k≤width) (hi : i<width) (hc : c<2)
    (hd : ReverseBuffersDisjoint width sb ss ob os) :
    (axpyAfter b wb ws yb ys ob os 0 s k).memory (sb+ss*i+c)=
      s.memory (sb+ss*i+c) := by
  apply axpy_after_memory_frame
  intro j hj
  exact ⟨by simpa using hd i hi j (by omega) c hc 0 (by omega),
    hd i hi j (by omega) c hc 1 (by omega)⟩

theorem axpy_after_source_complex (s : MachineState axpyProgram)
    (b width wb ws yb ys ob os k sb ss i : ℕ)
    (hk : k≤width) (hi : i<width) (hd : ReverseBuffersDisjoint width sb ss ob os) :
    axpyComplexAt (axpyAfter b wb ws yb ys ob os 0 s k).memory sb ss i =
      axpyComplexAt s.memory sb ss i := by
  apply Complex.ext
  · simpa [axpyComplexAt] using congrArg realValue
      (axpy_after_source s b width wb ws yb ys ob os k sb ss i 0 hk hi (by omega) hd)
  · simpa [axpyComplexAt] using congrArg realValue
      (axpy_after_source s b width wb ws yb ys ob os k sb ss i 1 hk hi (by omega) hd)

theorem axpy_after_destination (s : MachineState axpyProgram)
    (b width wb ws yb ys ob os k : ℕ)
    (hk : k≤width) (hos : 2≤os)
    (hwd : ReverseBuffersDisjoint width wb ws ob os)
    (hyd : ReverseBuffersDisjoint width yb ys ob os) :
    ∀ j<k,
      axpyComplexAt (axpyAfter b wb ws yb ys ob os 0 s k).memory ob os j =
        roundComplex b (axpyComplexAt s.memory yb ys j -
          roundComplexMul b (axpyComplexAt s.memory wb ws j)
            (⟨realValue (s.reals 0),realValue (s.reals 1)⟩ : ℂ)) := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    by_cases hjk : j=k
    · subst j
      change axpyComplexAt (axpyIteration _ b wb ws yb ys ob os (0+k)).memory ob os k = _
      rw [show 0+k=k by omega,axpy_iteration_value]
      rw [axpy_after_source_complex s b width wb ws yb ys ob os k yb ys k
        (by omega) (by omega) hyd]
      rw [axpy_after_source_complex s b width wb ws yb ys ob os k wb ws k
        (by omega) (by omega) hwd]
      rw [(axpy_after_coefficient s b wb ws yb ys ob os 0 k).1,
        (axpy_after_coefficient s b wb ws yb ys ob os 0 k).2]
    · have hp := ih (by omega) j (by omega)
      have h00 : ob+os*j≠ob+os*k := by
        intro he
        have hh := strided_component_injective ob os j k 0 0 hos (by omega) (by omega)
          (by simpa using he)
        exact hjk hh.1
      have h01 : ob+os*j≠ob+os*k+1 := by
        intro he
        have hh := strided_component_injective ob os j k 0 1 hos (by omega) (by omega)
          (by simpa using he)
        omega
      have h10 : ob+os*j+1≠ob+os*k := by
        intro he
        have hh := strided_component_injective ob os j k 1 0 hos (by omega) (by omega)
          (by simpa using he)
        omega
      have h11 : ob+os*j+1≠ob+os*k+1 := by
        intro he
        have hh := strided_component_injective ob os j k 1 1 hos (by omega) (by omega) he
        exact hjk hh.1
      have hosne : os≠0 := by omega
      simpa [axpyAfter,axpyIteration,axpyComplexAt,Function.update_apply,
        h00,h01,h10,h11,Ne.symm h00,Ne.symm h01,Ne.symm h10,Ne.symm h11,hjk,hosne] using hp

theorem axpy_entry_value {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState axpyProgram) (b width wb ws yb ys ob os : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hwb : s.naturals 4=wb) (hws : s.naturals 5=ws)
    (hyb : s.naturals 6=yb) (hys : s.naturals 7=ys)
    (hob : s.naturals 8=ob) (hoss : s.naturals 9=os)
    (hos : 2≤os) (hwd : ReverseBuffersDisjoint width wb ws ob os)
    (hyd : ReverseBuffersDisjoint width yb ys ob os) (j : ℕ) (hj : j<width) :
    axpyComplexAt (runFrom axpyProgram A tape s (25*width+4)).memory ob os j =
      roundComplex b (axpyComplexAt s.memory yb ys j -
        roundComplexMul b (axpyComplexAt s.memory wb ws j)
          (⟨realValue (s.reals 0),realValue (s.reals 1)⟩ : ℂ)) := by
  rw [axpy_entry_steps A tape s b width wb ws yb ys ob os hpc hs hp hw hwb hws hyb hys hob hoss]
  exact axpy_after_destination (axpyInitialize s) b width wb ws yb ys ob os width
    le_rfl hos hwd hyd j hj

theorem axpy_entry_memory_frame {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState axpyProgram) (b width wb ws yb ys ob os : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hwb : s.naturals 4=wb) (hws : s.naturals 5=ws)
    (hyb : s.naturals 6=yb) (hys : s.naturals 7=ys)
    (hob : s.naturals 8=ob) (hoss : s.naturals 9=os)
    (a : ℕ) (ha : ∀ j<width,a≠ob+os*j ∧ a≠ob+os*j+1) :
    (runFrom axpyProgram A tape s (25*width+4)).memory a=s.memory a := by
  rw [axpy_entry_steps A tape s b width wb ws yb ys ob os hpc hs hp hw hwb hws hyb hys hob hoss]
  exact axpy_after_memory_frame (axpyInitialize s) b wb ws yb ys ob os width a ha

end SchurFormal.QRAxpyVM
