module

public import Schur.QRNormalizeProgram

public section
namespace SchurFormal.QRNormalizeVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def normalizeAfter (b src dst i : ℕ)
    (s : MachineState normalizeProgram) : ℕ → MachineState normalizeProgram
  | 0 => s
  | k+1 => normalizeIteration (normalizeAfter b src dst i s k) b src dst (i+k)

theorem normalize_after_ready (s : MachineState normalizeProgram)
    (b width src dst i : ℕ) (d : ℝ) (h : NormalizeReady s b width src dst i d) (k : ℕ) :
    NormalizeReady (normalizeAfter b src dst i s k) b width src dst (i+k) d := by
  induction k with
  | zero => simpa [normalizeAfter] using h
  | succ k ih =>
    simpa only [normalizeAfter,Nat.add_assoc] using normalize_iteration_ready _ b width src dst (i+k) d ih

theorem normalize_loop_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normalizeProgram) (b width src dst i k : ℕ) (d : ℝ)
    (h : NormalizeReady s b width src dst i d) (hi : i+k ≤ width) (hd : d≠0) :
    runFrom normalizeProgram A tape s (14*k)=normalizeAfter b src dst i s k := by
  revert hi
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hi
    rw [Nat.mul_succ,runFrom_add,ih (by omega)]
    exact normalize_iteration_steps A tape _ b width src dst (i+k) d
      (normalize_after_ready s b width src dst i d h k) (by omega) hd

theorem normalize_after_metadata (s : MachineState normalizeProgram) (b src dst i k : ℕ) :
    (normalizeAfter b src dst i s k).precision=s.precision ∧
      (normalizeAfter b src dst i s k).usedBits=s.usedBits ∧
      (normalizeAfter b src dst i s k).reals 2=s.reals 2 := by
  induction k with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ k ih => simpa [normalizeAfter,normalizeIteration] using ih

theorem normalize_after_natural_frame (s : MachineState normalizeProgram)
    (b src dst i k : ℕ) (r : Fin 12) (h6 : r≠6) (h10 : r≠10) (h11 : r≠11) :
    (normalizeAfter b src dst i s k).naturals r=s.naturals r := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [normalizeAfter,normalizeIteration,h6,h10,h11] using ih

@[expose] def normalizeReturn (s : MachineState normalizeProgram) : MachineState normalizeProgram :=
  {s with pc:=23}

theorem normalize_return_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normalizeProgram) (b width src dst i : ℕ) (d : ℝ)
    (h : NormalizeReady s b width src dst i d) (hi : width ≤ i) :
    runFrom normalizeProgram A tape s 1=normalizeReturn s := by
  apply normalize_state_ext
  all_goals simp [runFrom,transition,normalizeProgram,normalizeReturn,h.pc,h.status,
    h.index,h.width,not_lt.mpr hi]

theorem normalize_entry_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normalizeProgram) (b width src dst : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hsrc : s.naturals 4=src) (hdst : s.naturals 5=dst)
    (hd : realValue (s.reals 2)≠0) :
    runFrom normalizeProgram A tape s (14*width+7)=
      normalizeReturn (normalizeAfter b src dst 0 (normalizeInitialize s b) width) := by
  have hr := normalize_initialize_ready s b width src dst (realValue (s.reals 2)) hs hp hw hsrc hdst rfl
  rw [show 14*width+7=6+(14*width+1) by omega,runFrom_add,
    normalize_initialize_steps A tape s b hpc hs hp hd,runFrom_add,
    normalize_loop_steps A tape _ b width src dst 0 width (realValue (s.reals 2)) hr (by omega) hd]
  exact normalize_return_steps A tape _ b width src dst (0+width) (realValue (s.reals 2))
    (normalize_after_ready _ b width src dst 0 (realValue (s.reals 2)) hr width) (by omega)

theorem normalize_entry_success_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normalizeProgram) (b width src dst : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hsrc : s.naturals 4=src) (hdst : s.naturals 5=dst)
    (hd : realValue (s.reals 2)≠0) :
    let t := runFrom normalizeProgram A tape s (14*width+7)
    t.pc=23 ∧ t.status=.running ∧ t.precision=some b ∧ t.usedBits=s.usedBits ∧
      t.reals 2=s.reals 2 ∧ t.naturals 9=0 := by
  rw [normalize_entry_steps A tape s b width src dst hpc hs hp hw hsrc hdst hd]
  have hr := normalize_after_ready _ b width src dst 0 (realValue (s.reals 2))
    (normalize_initialize_ready s b width src dst (realValue (s.reals 2)) hs hp hw hsrc hdst rfl) width
  have hm := normalize_after_metadata (normalizeInitialize s b) b src dst 0 width
  exact ⟨rfl,hr.status,hm.1.trans hp,hm.2.1,by simpa [normalizeInitialize,normalizeReturn] using hm.2.2,hr.flag⟩

theorem normalize_entry_success_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normalizeProgram) (b width src dst : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hsrc : s.naturals 4=src) (hdst : s.naturals 5=dst)
    (hd : realValue (s.reals 2)≠0) :
    ∀ i<14*width+7,(runFrom normalizeProgram A tape s i).pc≠23 := by
  have hr := normalize_entry_success_return A tape s b width src dst hpc hs hp hw hsrc hdst hd
  exact runFrom_prefix_avoids_halt A tape s (14*width+7) hr.2.1 23 0 rfl

theorem normalize_entry_reject_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normalizeProgram) (b : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hd : realValue (s.reals 2)=0) :
    let t := runFrom normalizeProgram A tape s 7
    t.pc=23 ∧ t.status=.running ∧ t.precision=some b ∧ t.usedBits=s.usedBits ∧
      t.memory=s.memory ∧ t.naturals 9=1 ∧
      ∀ i<7,(runFrom normalizeProgram A tape s i).pc≠23 := by
  have he := normalize_rejected_steps A tape s b hpc hs hp hd
  have ha : ∀ i<7,(runFrom normalizeProgram A tape s i).pc≠23 := by
    have hr : (runFrom normalizeProgram A tape s 7).status=.running := by rw [he];exact hs
    exact runFrom_prefix_avoids_halt A tape s 7 hr 23 0 rfl
  rw [he]
  exact ⟨rfl,hs,hp,rfl,rfl,by simp [normalizeRejected],ha⟩

theorem normalize_steps_bound (width : ℕ) : 14*width+7≤21*(width+1) := by omega

theorem normalizeProgram_inputFree : InputFree normalizeProgram := by
  intro pc
  fin_cases pc <;> trivial

end SchurFormal.QRNormalizeVM
