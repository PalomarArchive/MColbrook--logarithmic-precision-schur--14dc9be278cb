module

public import Schur.SamplerTaylorProgram
public import Mathlib.Tactic

/-! Fixed-loop execution count for the taylor-series program on every input. -/

public section
namespace SchurFormal.SamplerTaylorVM

open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def taylorAfter (b offset j : ℕ) (s : MachineState taylorProgram) :
    ℕ → MachineState taylorProgram
  | 0 => s
  | k + 1 => taylorIteration (taylorAfter b offset j s k) b offset (j + k)

theorem taylor_denominator_pos (b : ℕ) (hb : 2 ≤ b) (offset j : ℕ) :
    0 < realValue (roundBits b ((((2 * j + offset + 1) * (2 * j + offset + 1 + 1) : ℕ)) : ℝ)) := by
  exact qrRoundReal_pos b hb _ (by positivity)

theorem taylor_after_ready (s : MachineState taylorProgram) (b J offset j : ℕ)
    (h : TaylorReady s b J offset j) (k : ℕ) :
    TaylorReady (taylorAfter b offset j s k) b J offset (j + k) := by
  induction k with
  | zero => simpa only [taylorAfter, Nat.add_zero] using h
  | succ k ih =>
    simpa only [taylorAfter, Nat.add_assoc] using
      taylor_iteration_ready (taylorAfter b offset j s k) b J offset (j + k) ih

theorem taylor_loop_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState taylorProgram) (b : ℕ) (hb : 2 ≤ b) (J offset j k : ℕ)
    (h : TaylorReady s b J offset j) (hbound : j + k ≤ J) :
    runFrom taylorProgram A tape s (12 * k) = taylorAfter b offset j s k := by
  revert hbound
  induction k with
  | zero => intro hbound; rfl
  | succ k ih =>
    intro hbound
    rw [show 12 * (k + 1) = 12 * k + 12 by omega, runFrom_add, ih (by omega)]
    exact taylor_iteration_steps A tape (taylorAfter b offset j s k) b J offset (j + k)
      (taylor_after_ready s b J offset j h k) (by omega) (taylor_denominator_pos b hb offset (j + k)).ne'

theorem taylor_return_from_entry {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState taylorProgram) (b : ℕ) (hb : 2 ≤ b) (J offset : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hJ : s.naturals 4 = J) (hoffset : s.naturals 7 = offset) :
    runFrom taylorProgram A tape s (12 * J + 6) =
      taylorReturn (taylorAfter b offset 0 (taylorInitialize s b) J) := by
  have hready := taylor_initialize_ready s b J offset hs hp hJ hoffset
  rw [show 12 * J + 6 = 5 + (12 * J + 1) by omega, runFrom_add,
    taylor_initialize_steps A tape s b hpc hs hp, runFrom_add,
    taylor_loop_steps A tape (taylorInitialize s b) b hb J offset 0 J hready (by omega)]
  have hr := taylor_after_ready (taylorInitialize s b) b J offset 0 hready J
  exact taylor_return_steps A tape (taylorAfter b offset 0 (taylorInitialize s b) J)
    b J offset (0 + J) hr (by omega)

theorem taylor_after_frame (s : MachineState taylorProgram) (b offset j k : ℕ) :
    (taylorAfter b offset j s k).memory = s.memory ∧
      (taylorAfter b offset j s k).usedBits = s.usedBits ∧
      (taylorAfter b offset j s k).precision = s.precision ∧
      (taylorAfter b offset j s k).reals 1 = s.reals 1 ∧
      (taylorAfter b offset j s k).naturals 0 = s.naturals 0 ∧
      (taylorAfter b offset j s k).naturals 1 = s.naturals 1 ∧
      (taylorAfter b offset j s k).naturals 2 = s.naturals 2 := by
  induction k with
  | zero => simp [taylorAfter]
  | succ k ih => simpa [taylorAfter, taylorIteration] using ih

theorem taylor_entry_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState taylorProgram) (b : ℕ) (hb : 2 ≤ b) (J offset : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b)
    (hJ : s.naturals 4 = J) (hoffset : s.naturals 7 = offset) :
    (runFrom taylorProgram A tape s (12 * J + 6)).pc = 17 ∧
      (runFrom taylorProgram A tape s (12 * J + 6)).status = .running ∧
      ∀ i < 12 * J + 6, (runFrom taylorProgram A tape s i).pc ≠ 17 := by
  have he := taylor_return_from_entry A tape s b hb J offset hpc hs hp hJ hoffset
  have hr := taylor_after_ready (taylorInitialize s b) b J offset 0
    (taylor_initialize_ready s b J offset hs hp hJ hoffset) J
  have hstatus : (runFrom taylorProgram A tape s (12 * J + 6)).status = .running := by
    rw [he]
    exact hr.status
  refine ⟨by rw [he]; rfl, hstatus, ?_⟩
  exact runFrom_prefix_avoids_halt A tape s (12 * J + 6) hstatus 17 0 rfl

end SchurFormal.SamplerTaylorVM
