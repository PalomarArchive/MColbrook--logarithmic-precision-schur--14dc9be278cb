module

public import Schur.ExecutionComposition
public import Schur.SamplerOddRoundoff
public import Schur.SamplerRepresentability
public import Mathlib.Tactic

/-! A fixed finite odd-series evaluator. Inputs are power real0, ratio
real1, count nat4 and sign mode nat9 (zero for log, one for atan).
There are no input-matrix, memory or random-bit instructions. -/

public section
namespace SchurFormal.SamplerOddVM

open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

@[expose] def oddProgram : Program where
  extraLabels := 17
  realRegisters := 5
  extraNaturals := 8
  literals := 1
  constants := fun _ => 0
  code pc := match pc.val with
    | 0 => .natural 3 0 1
    | 1 => .literal 2 0 2
    | 2 => .natural 5 1 3
    | 3 => .natural 6 2 4
    | 4 => .natural 10 0 5
    | 5 => .naturalLess 3 4 6 17
    | 6 => .naturalArithmetic .mul 7 6 3 7
    | 7 => .naturalArithmetic .add 7 7 5 8
    | 8 => .castNatural 4 7 9
    | 9 => .arithmetic .div 3 0 4 10
    | 10 => .naturalArithmetic .mod 8 3 6 11
    | 11 => .naturalArithmetic .mul 8 8 9 12
    | 12 => .naturalEqual 8 10 13 14
    | 13 => .arithmetic .add 2 2 3 15
    | 14 => .arithmetic .sub 2 2 3 15
    | 15 => .arithmetic .mul 0 0 1 16
    | 16 => .naturalArithmetic .add 3 3 5 5
    | _ => .halt 0

instance oddProgram_realRegisters : NeZero oddProgram.realRegisters :=
  ⟨by change (5 : ℕ) ≠ 0; decide⟩

theorem odd_state_ext {s t : MachineState oddProgram}
    (hpc : s.pc = t.pc) (hr : s.reals = t.reals) (hn : s.naturals = t.naturals)
    (hm : s.memory = t.memory) (hp : s.precision = t.precision)
    (hb : s.usedBits = t.usedBits) (hs : s.status = t.status) : s = t := by
  cases s
  cases t
  simp_all

structure OddReady (s : MachineState oddProgram) (b J mode j : ℕ) : Prop where
  pc : s.pc = 5
  status : s.status = .running
  precision : s.precision = some b
  count : s.naturals 4 = J
  index : s.naturals 3 = j
  one : s.naturals 5 = 1
  two : s.naturals 6 = 2
  zero : s.naturals 10 = 0
  mode : s.naturals 9 = mode

@[expose] noncomputable def oddIteration (s : MachineState oddProgram) (b mode j : ℕ) :
    MachineState oddProgram :=
  let den := roundBits b ((2 * j + 1 : ℕ) : ℝ)
  let term := roundBits b (realValue (s.reals 0) / realValue den)
  let sum := roundBits b (if (j % 2) * mode = 0 then
    realValue (s.reals 2) + realValue term else realValue (s.reals 2) - realValue term)
  let power := roundBits b (realValue (s.reals 0) * realValue (s.reals 1))
  { s with
    pc := 5
    reals := Function.update (Function.update (Function.update
      (Function.update s.reals 4 den) 3 term) 2 sum) 0 power
    naturals := Function.update (Function.update (Function.update s.naturals
      7 (2 * j + 1)) 8 ((j % 2) * mode)) 3 (j + 1) }

@[expose] noncomputable def oddPrefix (s : MachineState oddProgram) (b j : ℕ) :
    MachineState oddProgram :=
  let den := roundBits b ((2 * j + 1 : ℕ) : ℝ)
  let term := roundBits b (realValue (s.reals 0) / realValue den)
  { s with
    pc := 10
    reals := Function.update (Function.update s.reals 4 den) 3 term
    naturals := Function.update s.naturals 7 (2 * j + 1) }

theorem odd_prefix_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState oddProgram) (b J mode j : ℕ) (h : OddReady s b J mode j)
    (hj : j < J) (hden : realValue (roundBits b ((2 * j + 1 : ℕ) : ℝ)) ≠ 0) :
    runFrom oddProgram A tape s 5 = oddPrefix s b j := by
  push_cast at hden
  apply odd_state_ext
  all_goals simp [runFrom, transition, oddProgram, naturalOperation, realOperation,
    h.pc, h.status, h.precision, h.count, h.index, h.one, h.two, h.zero, h.mode,
    hj, hden, oddPrefix]

theorem odd_suffix_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState oddProgram) (b J mode j : ℕ) (h : OddReady s b J mode j) :
    runFrom oddProgram A tape (oddPrefix s b j) 6 = oddIteration s b mode j := by
  by_cases hp : (j % 2) * mode = 0
  all_goals
    apply odd_state_ext
    all_goals simp [runFrom, transition, oddProgram, naturalOperation, realOperation,
      oddPrefix, oddIteration, h.pc, h.status, h.precision, h.count, h.index,
      h.one, h.two, h.zero, h.mode, hp]

theorem odd_iteration_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState oddProgram) (b J mode j : ℕ) (h : OddReady s b J mode j)
    (hj : j < J) (hden : realValue (roundBits b ((2 * j + 1 : ℕ) : ℝ)) ≠ 0) :
    runFrom oddProgram A tape s 11 = oddIteration s b mode j := by
  rw [show 11 = 5 + 6 by omega, runFrom_add, odd_prefix_steps A tape s b J mode j h hj hden]
  exact odd_suffix_steps A tape s b J mode j h

theorem odd_iteration_ready (s : MachineState oddProgram) (b J mode j : ℕ)
    (h : OddReady s b J mode j) :
    OddReady (oddIteration s b mode j) b J mode (j + 1) := by
  constructor <;> simp [oddIteration, oddProgram, h.status, h.precision, h.count, h.one, h.two,
    h.zero, h.mode, Fin.ext_iff]

@[expose] noncomputable def oddInitialize (s : MachineState oddProgram) (b : ℕ) :
    MachineState oddProgram :=
  { s with
    pc := 5
    reals := Function.update s.reals 2 (roundBits b 0)
    naturals := Function.update (Function.update (Function.update (Function.update
      s.naturals 3 0) 5 1) 6 2) 10 0 }

theorem odd_initialize_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState oddProgram) (b : ℕ) (hpc : s.pc = 0)
    (hs : s.status = .running) (hb : s.precision = some b) :
    runFrom oddProgram A tape s 5 = oddInitialize s b := by
  apply odd_state_ext
  all_goals simp [runFrom, transition, oddProgram, hpc, hs, hb, oddInitialize]

theorem odd_initialize_ready (s : MachineState oddProgram) (b J mode : ℕ)
    (hs : s.status = .running) (hb : s.precision = some b)
    (hJ : s.naturals 4 = J) (hmode : s.naturals 9 = mode) :
    OddReady (oddInitialize s b) b J mode 0 := by
  constructor <;> simp [oddInitialize, oddProgram, hs, hb, hJ, hmode, Fin.ext_iff]

@[expose] def oddReturn (s : MachineState oddProgram) : MachineState oddProgram :=
  { s with pc := 17 }

theorem odd_return_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState oddProgram) (b J mode j : ℕ) (h : OddReady s b J mode j)
    (hj : J ≤ j) : runFrom oddProgram A tape s 1 = oddReturn s := by
  apply odd_state_ext
  all_goals simp [runFrom, transition, oddProgram, h.pc, h.status, h.count, h.index,
    not_lt_of_ge hj, oddReturn]

end SchurFormal.SamplerOddVM
