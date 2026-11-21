module

public import Schur.QRReverseProgram
public import Schur.InputIrrelevance

public section
namespace SchurFormal.QRReverseVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def reverseAfter (b width src srcStride dst dstStride mode i : ℕ)
    (s : MachineState reverseProgram) : ℕ → MachineState reverseProgram
  | 0 => s
  | k+1 => reverseIteration
      (reverseAfter b width src srcStride dst dstStride mode i s k)
      b width src srcStride dst dstStride mode (i+k)

theorem reverse_after_ready (s : MachineState reverseProgram)
    (b width src srcStride dst dstStride mode i : ℕ)
    (h : ReverseReady s b width src srcStride dst dstStride mode i) (k : ℕ) :
    ReverseReady (reverseAfter b width src srcStride dst dstStride mode i s k)
      b width src srcStride dst dstStride mode (i+k) := by
  induction k with
  | zero => simpa [reverseAfter] using h
  | succ k ih =>
    simpa only [reverseAfter, Nat.add_assoc] using
      reverse_iteration_ready _ b width src srcStride dst dstStride mode (i+k) ih

theorem reverse_loop_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState reverseProgram) (b width src srcStride dst dstStride mode i k : ℕ)
    (h : ReverseReady s b width src srcStride dst dstStride mode i) (hi : i+k ≤ width) :
    runFrom reverseProgram A tape s (reverseCost mode*k) =
      reverseAfter b width src srcStride dst dstStride mode i s k := by
  revert hi
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hi
    rw [Nat.mul_succ, runFrom_add, ih (by omega)]
    exact reverse_iteration_steps A tape _ b width src srcStride dst dstStride mode (i+k)
      (reverse_after_ready s b width src srcStride dst dstStride mode i h k) (by omega)

theorem reverse_after_metadata (s : MachineState reverseProgram)
    (b width src srcStride dst dstStride mode i k : ℕ) :
    (reverseAfter b width src srcStride dst dstStride mode i s k).precision = s.precision ∧
      (reverseAfter b width src srcStride dst dstStride mode i s k).usedBits = s.usedBits := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih => exact ih

theorem reverse_after_natural_frame (s : MachineState reverseProgram)
    (b width src srcStride dst dstStride mode i k : ℕ) (r : Fin 16)
    (hr9 : r ≠ 9) (hr13 : r ≠ 13) (hr14 : r ≠ 14) (hr15 : r ≠ 15) :
    (reverseAfter b width src srcStride dst dstStride mode i s k).naturals r =
      s.naturals r := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [reverseAfter,reverseIteration,hr9,hr13,hr14,hr15] using ih

@[expose] def reverseReturn (s : MachineState reverseProgram) : MachineState reverseProgram :=
  {s with pc := 25}

theorem reverse_return_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState reverseProgram) (b width src srcStride dst dstStride mode i : ℕ)
    (h : ReverseReady s b width src srcStride dst dstStride mode i) (hi : width ≤ i) :
    runFrom reverseProgram A tape s 1 = reverseReturn s := by
  apply reverse_state_ext
  all_goals simp [runFrom,transition,reverseProgram,reverseReturn,h.pc,h.status,
    h.index,h.width,not_lt.mpr hi]

theorem reverse_entry_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState reverseProgram) (b width src srcStride dst dstStride mode : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hsrc : s.naturals 4=src)
    (hss : s.naturals 5=srcStride) (hdst : s.naturals 6=dst)
    (hds : s.naturals 7=dstStride) (hm : s.naturals 8=mode) :
    runFrom reverseProgram A tape s (reverseCost mode*width+5) =
      reverseReturn (reverseAfter b width src srcStride dst dstStride mode 0
        (reverseInitialize s b) width) := by
  have hready := reverse_initialize_ready s b width src srcStride dst dstStride mode
    hs hp hw hsrc hss hdst hds hm
  rw [show reverseCost mode*width+5=4+(reverseCost mode*width+1) by omega,
    runFrom_add,reverse_initialize_steps A tape s b hpc hs hp,runFrom_add,
    reverse_loop_steps A tape _ b width src srcStride dst dstStride mode 0 width
      hready (by omega)]
  exact reverse_return_steps A tape _ b width src srcStride dst dstStride mode (0+width)
    (reverse_after_ready _ b width src srcStride dst dstStride mode 0 hready width) (by omega)

theorem reverse_entry_return {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState reverseProgram) (b width src srcStride dst dstStride mode : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hsrc : s.naturals 4=src)
    (hss : s.naturals 5=srcStride) (hdst : s.naturals 6=dst)
    (hds : s.naturals 7=dstStride) (hm : s.naturals 8=mode) :
    let t := runFrom reverseProgram A tape s (reverseCost mode*width+5)
    t.pc=25 ∧ t.status=.running ∧ t.precision=some b ∧ t.usedBits=s.usedBits := by
  rw [reverse_entry_steps A tape s b width src srcStride dst dstStride mode
    hpc hs hp hw hsrc hss hdst hds hm]
  have hr := reverse_after_ready _ b width src srcStride dst dstStride mode 0
    (reverse_initialize_ready s b width src srcStride dst dstStride mode
      hs hp hw hsrc hss hdst hds hm) width
  have hmeta := reverse_after_metadata (reverseInitialize s b)
    b width src srcStride dst dstStride mode 0 width
  exact ⟨rfl,hr.status,hmeta.1.trans hp,hmeta.2⟩

theorem reverse_entry_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState reverseProgram) (b width src srcStride dst dstStride mode : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals 3=width) (hsrc : s.naturals 4=src)
    (hss : s.naturals 5=srcStride) (hdst : s.naturals 6=dst)
    (hds : s.naturals 7=dstStride) (hm : s.naturals 8=mode) :
    ∀ i < reverseCost mode*width+5,
      (runFrom reverseProgram A tape s i).pc ≠ 25 := by
  have hr := reverse_entry_return A tape s b width src srcStride dst dstStride mode
    hpc hs hp hw hsrc hss hdst hds hm
  exact runFrom_prefix_avoids_halt A tape s (reverseCost mode*width+5) hr.2.1 25 0 rfl

theorem reverse_steps_bound (mode width : ℕ) : reverseCost mode*width+5 ≤ 16*width+5 := by
  unfold reverseCost
  split <;> omega

theorem reverseProgram_inputFree : InputFree reverseProgram := by
  intro pc
  fin_cases pc <;> trivial

end SchurFormal.QRReverseVM
