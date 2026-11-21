module

public import Schur.QRAxpyProgram

public section
namespace SchurFormal.QRAxpyVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def axpyAfter (b wb ws yb ys ob os i : ℕ)
    (s : MachineState axpyProgram) : ℕ → MachineState axpyProgram
  | 0 => s
  | k+1 => axpyIteration (axpyAfter b wb ws yb ys ob os i s k)
      b wb ws yb ys ob os (i+k)

theorem axpy_after_ready (s : MachineState axpyProgram)
    (b width wb ws yb ys ob os i : ℕ) (h : AxpyReady s b width wb ws yb ys ob os i) (k : ℕ) :
    AxpyReady (axpyAfter b wb ws yb ys ob os i s k) b width wb ws yb ys ob os (i+k) := by
  induction k with
  | zero => simpa [axpyAfter] using h
  | succ k ih =>
    simpa only [axpyAfter,Nat.add_assoc] using axpy_iteration_ready _ b width wb ws yb ys ob os (i+k) ih

theorem axpy_loop_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState axpyProgram) (b width wb ws yb ys ob os i k : ℕ)
    (h : AxpyReady s b width wb ws yb ys ob os i) (hi : i+k≤width) :
    runFrom axpyProgram A tape s (25*k)=axpyAfter b wb ws yb ys ob os i s k := by
  revert hi
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hi
    rw [Nat.mul_succ,runFrom_add,ih (by omega)]
    exact axpy_iteration_steps A tape _ b width wb ws yb ys ob os (i+k)
      (axpy_after_ready s b width wb ws yb ys ob os i h k) (by omega)

theorem axpy_after_metadata (s : MachineState axpyProgram) (b wb ws yb ys ob os i k : ℕ) :
    (axpyAfter b wb ws yb ys ob os i s k).precision=s.precision ∧
      (axpyAfter b wb ws yb ys ob os i s k).usedBits=s.usedBits := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => exact ih

theorem axpy_after_coefficient (s : MachineState axpyProgram) (b wb ws yb ys ob os i k : ℕ) :
    (axpyAfter b wb ws yb ys ob os i s k).reals 0=s.reals 0 ∧
      (axpyAfter b wb ws yb ys ob os i s k).reals 1=s.reals 1 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => simpa [axpyAfter,axpyIteration] using ih

theorem axpy_after_natural_frame (s : MachineState axpyProgram)
    (b wb ws yb ys ob os i k : ℕ) (r : Fin 16)
    (h10 : r≠10) (h13 : r≠13) (h14 : r≠14) (h15 : r≠15) :
    (axpyAfter b wb ws yb ys ob os i s k).naturals r=s.naturals r := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [axpyAfter,axpyIteration,h10,h13,h14,h15] using ih

@[expose] def axpyReturn (s : MachineState axpyProgram) : MachineState axpyProgram :=
  {s with pc:=40}

theorem axpy_return_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState axpyProgram) (b width wb ws yb ys ob os i : ℕ)
    (h : AxpyReady s b width wb ws yb ys ob os i) (hi : width ≤ i) :
    runFrom axpyProgram A tape s 1=axpyReturn s := by
  apply axpy_state_ext
  all_goals simp [runFrom,transition,axpyProgram,axpyReturn,h.pc,h.status,
    h.index,h.width,not_lt.mpr hi]

theorem axpy_entry_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState axpyProgram) (b width wb ws yb ys ob os : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hwb : s.naturals 4=wb) (hws : s.naturals 5=ws)
    (hyb : s.naturals 6=yb) (hys : s.naturals 7=ys)
    (hob : s.naturals 8=ob) (hos : s.naturals 9=os) :
    runFrom axpyProgram A tape s (25*width+4)=
      axpyReturn (axpyAfter b wb ws yb ys ob os 0 (axpyInitialize s) width) := by
  have hr := axpy_initialize_ready s b width wb ws yb ys ob os hs hp hw hwb hws hyb hys hob hos
  rw [show 25*width+4=3+(25*width+1) by omega,runFrom_add,
    axpy_initialize_steps A tape s hpc hs,runFrom_add,
    axpy_loop_steps A tape _ b width wb ws yb ys ob os 0 width hr (by omega)]
  exact axpy_return_steps A tape _ b width wb ws yb ys ob os (0+width)
    (axpy_after_ready _ b width wb ws yb ys ob os 0 hr width) (by omega)

theorem axpy_entry_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState axpyProgram) (b width wb ws yb ys ob os : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hwb : s.naturals 4=wb) (hws : s.naturals 5=ws)
    (hyb : s.naturals 6=yb) (hys : s.naturals 7=ys)
    (hob : s.naturals 8=ob) (hos : s.naturals 9=os) :
    let t := runFrom axpyProgram A tape s (25*width+4)
    t.pc=40 ∧ t.status=.running ∧ t.precision=some b ∧ t.usedBits=s.usedBits ∧
      t.reals 0=s.reals 0 ∧ t.reals 1=s.reals 1 := by
  rw [axpy_entry_steps A tape s b width wb ws yb ys ob os hpc hs hp hw hwb hws hyb hys hob hos]
  have hr := axpy_after_ready _ b width wb ws yb ys ob os 0
    (axpy_initialize_ready s b width wb ws yb ys ob os hs hp hw hwb hws hyb hys hob hos) width
  have hm := axpy_after_metadata (axpyInitialize s) b wb ws yb ys ob os 0 width
  have hc := axpy_after_coefficient (axpyInitialize s) b wb ws yb ys ob os 0 width
  exact ⟨rfl,hr.status,hm.1.trans hp,hm.2,hc.1,hc.2⟩

theorem axpy_entry_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState axpyProgram) (b width wb ws yb ys ob os : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hwb : s.naturals 4=wb) (hws : s.naturals 5=ws)
    (hyb : s.naturals 6=yb) (hys : s.naturals 7=ys)
    (hob : s.naturals 8=ob) (hos : s.naturals 9=os) :
    ∀ i<25*width+4,(runFrom axpyProgram A tape s i).pc≠40 := by
  have hr := axpy_entry_return A tape s b width wb ws yb ys ob os hpc hs hp hw hwb hws hyb hys hob hos
  exact runFrom_prefix_avoids_halt A tape s (25*width+4) hr.2.1 40 0 rfl

theorem axpy_steps_bound (width : ℕ) : 25*width+4≤29*(width+1) := by omega

theorem axpyProgram_inputFree : InputFree axpyProgram := by
  intro pc
  fin_cases pc <;> trivial

end SchurFormal.QRAxpyVM
