module

public import Schur.SamplerOddProgram
public import Mathlib.Tactic

/-! Fixed-loop execution count for the odd-series program on every input. -/

public section
namespace SchurFormal.SamplerOddVM

open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def oddAfter (b mode j : ℕ) (s : MachineState oddProgram) :
    ℕ → MachineState oddProgram
  | 0 => s
  | k + 1 => oddIteration (oddAfter b mode j s k) b mode (j + k)

theorem odd_denominator_pos (b : ℕ) (hb : 2 ≤ b) (j : ℕ) :
    0 < realValue (roundBits b ((2 * j + 1 : ℕ) : ℝ)) := by
  exact qrRoundReal_pos b hb _ (by positivity)

theorem odd_after_ready (s : MachineState oddProgram) (b J mode j : ℕ)
    (h : OddReady s b J mode j) (k : ℕ) :
    OddReady (oddAfter b mode j s k) b J mode (j + k) := by
  induction k with
  | zero => simpa only [oddAfter, Nat.add_zero] using h
  | succ k ih =>
    simpa only [oddAfter, Nat.add_assoc] using
      odd_iteration_ready (oddAfter b mode j s k) b J mode (j + k) ih

theorem odd_loop_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState oddProgram) (b : ℕ) (hb : 2 ≤ b) (J mode j k : ℕ)
    (h : OddReady s b J mode j) (hbound : j + k ≤ J) :
    runFrom oddProgram A tape s (11 * k) = oddAfter b mode j s k := by
  revert hbound
  induction k with
  | zero => intro hbound; rfl
  | succ k ih =>
    intro hbound
    rw [show 11 * (k + 1) = 11 * k + 11 by omega, runFrom_add, ih (by omega)]
    exact odd_iteration_steps A tape (oddAfter b mode j s k) b J mode (j + k)
      (odd_after_ready s b J mode j h k) (by omega) (odd_denominator_pos b hb (j + k)).ne'

theorem odd_return_from_entry {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState oddProgram) (b : ℕ) (hb : 2 ≤ b) (J mode : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hJ : s.naturals 4 = J) (hmode : s.naturals 9 = mode) :
    runFrom oddProgram A tape s (11 * J + 6) =
      oddReturn (oddAfter b mode 0 (oddInitialize s b) J) := by
  have hready := odd_initialize_ready s b J mode hs hp hJ hmode
  rw [show 11 * J + 6 = 5 + (11 * J + 1) by omega, runFrom_add,
    odd_initialize_steps A tape s b hpc hs hp, runFrom_add,
    odd_loop_steps A tape (oddInitialize s b) b hb J mode 0 J hready (by omega)]
  have hr := odd_after_ready (oddInitialize s b) b J mode 0 hready J
  exact odd_return_steps A tape (oddAfter b mode 0 (oddInitialize s b) J)
    b J mode (0 + J) hr (by omega)

theorem odd_after_frame (s : MachineState oddProgram) (b mode j k : ℕ) :
    (oddAfter b mode j s k).memory = s.memory ∧
      (oddAfter b mode j s k).usedBits = s.usedBits ∧
      (oddAfter b mode j s k).precision = s.precision ∧
      (oddAfter b mode j s k).reals 1 = s.reals 1 ∧
      (oddAfter b mode j s k).naturals 0 = s.naturals 0 ∧
      (oddAfter b mode j s k).naturals 1 = s.naturals 1 ∧
      (oddAfter b mode j s k).naturals 2 = s.naturals 2 := by
  induction k with
  | zero => simp [oddAfter]
  | succ k ih => simpa [oddAfter, oddIteration] using ih

theorem odd_entry_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState oddProgram) (b : ℕ) (hb : 2 ≤ b) (J mode : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hJ : s.naturals 4 = J) (hmode : s.naturals 9 = mode) :
    (runFrom oddProgram A tape s (11 * J + 6)).pc = 17 ∧
      (runFrom oddProgram A tape s (11 * J + 6)).status = .running ∧
      ∀ i < 11 * J + 6, (runFrom oddProgram A tape s i).pc ≠ 17 := by
  have he := odd_return_from_entry A tape s b hb J mode hpc hs hp hJ hmode
  have hr := odd_after_ready (oddInitialize s b) b J mode 0
    (odd_initialize_ready s b J mode hs hp hJ hmode) J
  have hstatus : (runFrom oddProgram A tape s (11 * J + 6)).status = .running := by
    rw [he]
    exact hr.status
  refine ⟨by rw [he]; rfl, hstatus, ?_⟩
  exact runFrom_prefix_avoids_halt A tape s (11 * J + 6) hstatus 17 0 rfl

end SchurFormal.SamplerOddVM
