module

public import Schur.ExecutionComposition
public import Mathlib.Tactic

/-! A bounded native doubling loop. It uses only the original natural
instructions, works before precision selection, and has an active return. -/

public section
namespace SchurFormal.PowerTwoVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def powerProgram : Program where
  extraLabels := 7
  realRegisters := 0
  extraNaturals := 5
  literals := 0
  constants := Fin.elim0
  code pc := match pc.val with
    | 0 => .natural 4 0 1
    | 1 => .natural 5 1 2
    | 2 => .natural 6 1 3
    | 3 => .natural 7 2 4
    | 4 => .naturalLess 4 3 5 7
    | 5 => .naturalArithmetic .mul 5 5 7 6
    | 6 => .naturalArithmetic .add 4 4 6 4
    | _ => .halt 5

theorem power_state_ext {s t : MachineState powerProgram}
    (hpc : s.pc = t.pc) (hr : s.reals = t.reals) (hn : s.naturals = t.naturals)
    (hm : s.memory = t.memory) (hp : s.precision = t.precision)
    (hb : s.usedBits = t.usedBits) (hs : s.status = t.status) : s = t := by
  cases s
  cases t
  simp_all

structure PowerReady (s : MachineState powerProgram) (width i p : ℕ) : Prop where
  pc : s.pc = 4
  status : s.status = .running
  width : s.naturals 3 = width
  index : s.naturals 4 = i
  power : s.naturals 5 = p
  one : s.naturals 6 = 1
  two : s.naturals 7 = 2

@[expose] def powerIteration (s : MachineState powerProgram) (i p : ℕ) :
    MachineState powerProgram :=
  { s with
    pc := 4
    naturals := Function.update (Function.update s.naturals 5 (p * 2)) 4 (i + 1) }

theorem power_iteration_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState powerProgram) (width i p : ℕ) (h : PowerReady s width i p)
    (hi : i < width) :
    runFrom powerProgram A tape s 3 = powerIteration s i p := by
  apply power_state_ext
  all_goals simp [runFrom, transition, powerProgram, h.pc, h.status, h.width,
    h.index, h.power, h.one, h.two, hi, powerIteration, naturalOperation]

theorem power_iteration_ready (s : MachineState powerProgram) (width i p : ℕ)
    (h : PowerReady s width i p) :
    PowerReady (powerIteration s i p) width (i + 1) (p * 2) := by
  constructor <;> simp [powerIteration, powerProgram, h.status, h.width, h.one, h.two]

@[expose] def powerAfter (i p : ℕ) (s : MachineState powerProgram) :
    ℕ → MachineState powerProgram
  | 0 => s
  | k + 1 => powerIteration (powerAfter i p s k) (i + k) (p * 2 ^ k)

theorem power_after_ready (s : MachineState powerProgram) (width i p : ℕ)
    (h : PowerReady s width i p) (k : ℕ) :
    PowerReady (powerAfter i p s k) width (i + k) (p * 2 ^ k) := by
  induction k with
  | zero => simpa [powerAfter] using h
  | succ k ih =>
    simpa only [powerAfter, pow_succ, Nat.add_assoc, Nat.mul_assoc] using
      power_iteration_ready (powerAfter i p s k) width (i + k) (p * 2 ^ k) ih

theorem power_loop_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState powerProgram) (width i p k : ℕ)
    (h : PowerReady s width i p) (hbound : i + k ≤ width) :
    runFrom powerProgram A tape s (3 * k) = powerAfter i p s k := by
  revert hbound
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hbound
    rw [show 3 * (k + 1) = 3 * k + 3 by omega, runFrom_add, ih (by omega)]
    exact power_iteration_steps A tape (powerAfter i p s k) width (i + k) (p * 2 ^ k)
      (power_after_ready s width i p h k) (by omega)

@[expose] def powerInitialize (s : MachineState powerProgram) : MachineState powerProgram :=
  { s with
    pc := 4
    naturals := Function.update (Function.update (Function.update
      (Function.update s.naturals 4 0) 5 1) 6 1) 7 2 }

theorem power_initialize_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState powerProgram) (hpc : s.pc = 0) (hs : s.status = .running) :
    runFrom powerProgram A tape s 4 = powerInitialize s := by
  apply power_state_ext
  all_goals simp [runFrom, transition, powerProgram, hpc, hs, powerInitialize]

theorem power_initialize_ready (s : MachineState powerProgram) (width : ℕ)
    (hs : s.status = .running) (hm : s.naturals 3 = width) :
    PowerReady (powerInitialize s) width 0 1 := by
  constructor <;> simp [powerInitialize, powerProgram, hs, hm]

@[expose] def powerReturn (s : MachineState powerProgram) : MachineState powerProgram :=
  { s with pc := 7 }

theorem power_return_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState powerProgram) (width i p : ℕ) (h : PowerReady s width i p)
    (hi : width ≤ i) :
    runFrom powerProgram A tape s 1 = powerReturn s := by
  apply power_state_ext
  all_goals simp [runFrom, transition, powerProgram, h.pc, h.status, h.width,
    h.index, not_lt_of_ge hi, powerReturn]

theorem power_return_from_entry {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState powerProgram) (width : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hm : s.naturals 3 = width) :
    runFrom powerProgram A tape s (3 * width + 5) =
      powerReturn (powerAfter 0 1 (powerInitialize s) width) := by
  have hready := power_initialize_ready s width hs hm
  rw [show 3 * width + 5 = 4 + (3 * width + 1) by omega, runFrom_add,
    power_initialize_steps A tape s hpc hs, runFrom_add,
    power_loop_steps A tape (powerInitialize s) width 0 1 width hready (by omega)]
  exact power_return_steps A tape _ width (0 + width) (1 * 2 ^ width)
    (power_after_ready (powerInitialize s) width 0 1 hready width) (by omega)

theorem power_evaluate_entry {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState powerProgram) (width : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hm : s.naturals 3 = width) :
    let final := runFrom powerProgram A tape s (3 * width + 5)
    final.pc = 7 ∧ final.status = .running ∧ final.naturals 5 = 2 ^ width := by
  rw [power_return_from_entry A tape s width hpc hs hm]
  have hr := power_after_ready (powerInitialize s) width 0 1
    (power_initialize_ready s width hs hm) width
  exact ⟨rfl, hr.status, by simpa only [powerReturn, one_mul] using hr.power⟩

theorem power_entry_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState powerProgram) (width : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hm : s.naturals 3 = width) :
    ∀ i < 3 * width + 5, (runFrom powerProgram A tape s i).pc ≠ 7 :=
  runFrom_prefix_avoids_halt A tape s (3 * width + 5)
    (power_evaluate_entry A tape s width hpc hs hm).2.1 7 5 rfl


theorem power_after_frame (i p : ℕ) (s : MachineState powerProgram) (k : ℕ) :
    (powerAfter i p s k).reals = s.reals ∧
      (powerAfter i p s k).precision = s.precision ∧
      (powerAfter i p s k).memory = s.memory ∧
      (powerAfter i p s k).usedBits = s.usedBits ∧
      ∀ r, r ≠ 4 → r ≠ 5 → (powerAfter i p s k).naturals r = s.naturals r := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
  | succ k ih =>
    rcases ih with ⟨hr, hp, hm, hb, hn⟩
    refine ⟨hr, hp, hm, hb, ?_⟩
    intro r hr4 hr5
    simpa [powerAfter, powerIteration, hr4, hr5] using hn r hr4 hr5

theorem power_entry_frame {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState powerProgram) (width : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hm : s.naturals 3 = width) :
    let final := runFrom powerProgram A tape s (3 * width + 5)
    final.reals = s.reals ∧ final.precision = s.precision ∧
      final.memory = s.memory ∧ final.usedBits = s.usedBits ∧
      ∀ r, r ≠ 4 → r ≠ 5 → r ≠ 6 → r ≠ 7 → final.naturals r = s.naturals r := by
  rw [power_return_from_entry A tape s width hpc hs hm]
  obtain ⟨hr, hp, hmem, hb, hn⟩ := power_after_frame 0 1 (powerInitialize s) width
  refine ⟨hr, hp, hmem, hb, ?_⟩
  intro r hr4 hr5 hr6 hr7
  simpa [powerReturn, powerInitialize, hr4, hr5, hr6, hr7] using hn r hr4 hr5


end SchurFormal.PowerTwoVM
