module

public import Schur.ExecutionComposition

public section

namespace SchurFormal.SelectorVM

open SchurFormal.Operational

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def selectorProgram : Program where
  extraLabels := 9
  realRegisters := 1
  extraNaturals := 6
  literals := 0
  constants := Fin.elim0
  code pc := match pc.val with
    | 0 => .natural 5 0 1
    | 1 => .natural 6 1 2
    | 2 => .natural 8 1 4
    | 4 => .naturalArithmetic .mul 7 3 6 5
    | 5 => .naturalLess 7 0 6 9
    | 6 => .naturalArithmetic .add 5 5 8 7
    | 7 => .naturalArithmetic .mul 6 6 4 4
    | _ => .halt 5

theorem state_ext {s t : MachineState selectorProgram}
    (hpc : s.pc = t.pc) (hr : s.reals = t.reals) (hn : s.naturals = t.naturals)
    (hm : s.memory = t.memory) (hp : s.precision = t.precision)
    (hb : s.usedBits = t.usedBits) (hs : s.status = t.status) : s = t := by
  cases s
  cases t
  simp_all

structure SearchReady (s : MachineState selectorProgram) (u v base e p : ℕ) : Prop where
  pc : s.pc = 4
  status : s.status = .running
  numerator : s.naturals 0 = u
  denominator : s.naturals 3 = v
  multiplier : s.naturals 4 = base
  index : s.naturals 5 = e
  power : s.naturals 6 = p
  one : s.naturals 8 = 1

@[expose] def iterationState (s : MachineState selectorProgram) (v base e p : ℕ) :
    MachineState selectorProgram :=
  { s with
    pc := 4
    naturals := Function.update (Function.update (Function.update s.naturals
      7 (v * p)) 5 (e + 1)) 6 (p * base) }

theorem iteration_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState selectorProgram) (u v base e p : ℕ)
    (h : SearchReady s u v base e p) (hlt : v * p < u) :
    runFrom selectorProgram A tape s 4 = iterationState s v base e p := by
  apply state_ext
  all_goals simp [runFrom, transition, selectorProgram, naturalOperation,
    h.pc, h.status, h.numerator, h.denominator, h.multiplier, h.index,
    h.power, h.one, hlt, iterationState]

theorem iteration_ready (s : MachineState selectorProgram) (u v base e p : ℕ)
    (h : SearchReady s u v base e p) :
    SearchReady (iterationState s v base e p) u v base (e + 1) (p * base) := by
  constructor <;> simp [iterationState, selectorProgram, Fin.ext_iff,
    h.status, h.numerator, h.denominator, h.multiplier, h.one]

@[expose] def initializeState (s : MachineState selectorProgram) :
    MachineState selectorProgram :=
  { s with
    pc := 4
    naturals := Function.update (Function.update (Function.update s.naturals 5 0) 6 1) 8 1 }

theorem initialize_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState selectorProgram) (hpc : s.pc = 0) (hs : s.status = .running) :
    runFrom selectorProgram A tape s 3 = initializeState s := by
  apply state_ext
  all_goals simp [runFrom, transition, selectorProgram, hpc, hs, initializeState]

theorem initialize_ready (s : MachineState selectorProgram) (u v base : ℕ)
    (hs : s.status = .running) (hu : s.naturals 0 = u)
    (hv : s.naturals 3 = v) (hbase : s.naturals 4 = base) :
    SearchReady (initializeState s) u v base 0 1 := by
  constructor <;> simp [initializeState, hs, hu, hv, hbase]

@[expose] def finishState (s : MachineState selectorProgram) (v e p : ℕ) :
    MachineState selectorProgram :=
  { s with
    pc := 9
    naturals := Function.update s.naturals 7 (v * p)
    status := .halted e }

theorem finish_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState selectorProgram) (u v base e p : ℕ)
    (h : SearchReady s u v base e p) (hge : u ≤ v * p) :
    runFrom selectorProgram A tape s 3 = finishState s v e p := by
  apply state_ext
  all_goals simp [runFrom, transition, selectorProgram, naturalOperation,
    h.pc, h.status, h.numerator, h.denominator, h.index, h.power,
    not_lt_of_ge hge, finishState]

@[expose] def iterateAfter (v base : ℕ) :
    ℕ → ℕ → MachineState selectorProgram → ℕ → MachineState selectorProgram
  | _, _, s, 0 => s
  | e, p, s, k + 1 => iterateAfter v base (e + 1) (p * base)
      (iterationState s v base e p) k

theorem iterateAfter_ready (u v base e p k : ℕ) (s : MachineState selectorProgram)
    (h : SearchReady s u v base e p) :
    SearchReady (iterateAfter v base e p s k) u v base (e + k) (p * base ^ k) := by
  induction k generalizing e p s with
  | zero => simpa [iterateAfter] using h
  | succ k ih =>
    simpa [iterateAfter, pow_succ, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm,
      Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using
      ih (e + 1) (p * base) (iterationState s v base e p)
        (iteration_ready s u v base e p h)

theorem loop_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (u v base e p k : ℕ) (s : MachineState selectorProgram)
    (h : SearchReady s u v base e p)
    (hbefore : ∀ j < k, v * (p * base ^ j) < u) :
    runFrom selectorProgram A tape s (4 * k) = iterateAfter v base e p s k := by
  induction k generalizing e p s with
  | zero => rfl
  | succ k ih =>
    have hfirst : v * p < u := by simpa using hbefore 0 (by omega)
    have htail : ∀ j < k, v * ((p * base) * base ^ j) < u := by
      intro j hj
      have hp : (p * base) * base ^ j = p * base ^ (j + 1) := by rw [pow_succ]; ring
      rw [hp]
      exact hbefore (j + 1) (by omega)
    rw [show 4 * (k + 1) = 4 + 4 * k by omega,
      runFrom_add, iteration_steps A tape s u v base e p h hfirst]
    exact ih (e + 1) (p * base) (iterationState s v base e p)
      (iteration_ready s u v base e p h) htail

@[expose] def returnState (s : MachineState selectorProgram) (v p : ℕ) :
    MachineState selectorProgram :=
  { s with
    pc := 9
    naturals := Function.update s.naturals 7 (v * p) }

theorem return_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState selectorProgram) (u v base e p : ℕ)
    (h : SearchReady s u v base e p) (hge : u ≤ v * p) :
    runFrom selectorProgram A tape s 2 = returnState s v p := by
  apply state_ext
  all_goals simp [runFrom, transition, selectorProgram, naturalOperation,
    h.pc, h.status, h.numerator, h.denominator, h.power,
    not_lt_of_ge hge, returnState]

@[expose] def selectorAfter (_u v base e : ℕ) (s : MachineState selectorProgram) :
    MachineState selectorProgram :=
  returnState (iterateAfter v base 0 1 (initializeState s) e) v (base ^ e)

theorem selectorAfter_status (u v base e : ℕ) (s : MachineState selectorProgram)
    (hs : s.status = .running) (hu : s.naturals 0 = u)
    (hv : s.naturals 3 = v) (hbase : s.naturals 4 = base) :
    (selectorAfter u v base e s).status = .running := by
  exact (iterateAfter_ready u v base 0 1 e (initializeState s)
    (initialize_ready s u v base hs hu hv hbase)).status

theorem selectorAfter_index (u v base e : ℕ) (s : MachineState selectorProgram)
    (hs : s.status = .running) (hu : s.naturals 0 = u)
    (hv : s.naturals 3 = v) (hbase : s.naturals 4 = base) :
    (selectorAfter u v base e s).naturals 5 = e := by
  have h := (iterateAfter_ready u v base 0 1 e (initializeState s)
    (initialize_ready s u v base hs hu hv hbase)).index
  simpa [selectorAfter, returnState] using h

theorem selector_return_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (u v base e : ℕ) (s : MachineState selectorProgram)
    (hpc : s.pc = 0) (hs : s.status = .running)
    (hu : s.naturals 0 = u) (hv : s.naturals 3 = v) (hbase : s.naturals 4 = base)
    (hbefore : ∀ j < e, v * base ^ j < u) (hterminal : u ≤ v * base ^ e) :
    runFrom selectorProgram A tape s (4 * e + 5) = selectorAfter u v base e s := by
  have hready := initialize_ready s u v base hs hu hv hbase
  have hstart := initialize_steps A tape s hpc hs
  have hloop := loop_steps A tape u v base 0 1 e (initializeState s) hready
    (by simpa using hbefore)
  have hdone : SearchReady (iterateAfter v base 0 1 (initializeState s) e)
      u v base e (base ^ e) := by
    simpa using iterateAfter_ready u v base 0 1 e (initializeState s) hready
  have hlast := return_steps A tape (iterateAfter v base 0 1 (initializeState s) e)
    u v base e (base ^ e) hdone hterminal
  rw [show 4 * e + 5 = 3 + 4 * e + 2 by omega,
    runFrom_add, runFrom_add, hstart, hloop, hlast]
  rfl

theorem selector_halts {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (u v base e : ℕ) (s : MachineState selectorProgram)
    (hpc : s.pc = 0) (hs : s.status = .running)
    (hu : s.naturals 0 = u) (hv : s.naturals 3 = v) (hbase : s.naturals 4 = base)
    (hbefore : ∀ j < e, v * base ^ j < u) (hterminal : u ≤ v * base ^ e) :
    (runFrom selectorProgram A tape s (4 * e + 6)).status = .halted e := by
  have hret := selector_return_steps A tape u v base e s hpc hs hu hv hbase hbefore hterminal
  have hrs := selectorAfter_status u v base e s hs hu hv hbase
  have hri := selectorAfter_index u v base e s hs hu hv hbase
  change (transition selectorProgram A tape
    (runFrom selectorProgram A tape s (4 * e + 5))).status = .halted e
  rw [hret]
  have hrpc : (selectorAfter u v base e s).pc = 9 := rfl
  simp [transition, hrs, hrpc, selectorProgram, hri]

theorem selector_prefix_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (u v base e : ℕ) (s : MachineState selectorProgram)
    (hpc : s.pc = 0) (hs : s.status = .running)
    (hu : s.naturals 0 = u) (hv : s.naturals 3 = v) (hbase : s.naturals 4 = base)
    (hbefore : ∀ j < e, v * base ^ j < u) (hterminal : u ≤ v * base ^ e) :
    ∀ i < 4 * e + 5, (runFrom selectorProgram A tape s i).pc ≠ 9 := by
  have hret := selector_return_steps A tape u v base e s hpc hs hu hv hbase hbefore hterminal
  have hr : (runFrom selectorProgram A tape s (4 * e + 5)).status = .running := by
    rw [hret]
    exact selectorAfter_status u v base e s hs hu hv hbase
  exact runFrom_prefix_avoids_halt A tape s (4 * e + 5) hr 9 5 rfl

end SchurFormal.SelectorVM
