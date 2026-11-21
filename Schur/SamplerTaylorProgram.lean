module

public import Schur.ExecutionComposition
public import Schur.SamplerTaylorRoundoff
public import Schur.SamplerRepresentability
public import Schur.StoredSign
public import Mathlib.Tactic

/-! Fixed finite cached Taylor-term/sum code. Inputs are term real0,
ratio real1, update count nat4, and offset nat7 (zero for cos, one for sin). -/

public section
namespace SchurFormal.SamplerTaylorVM

open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

@[expose] def taylorProgram : Program where
  extraLabels := 17
  realRegisters := 6
  extraNaturals := 8
  literals := 1
  constants := fun _ => 0
  code pc := match pc.val with
    | 0 => .natural 3 0 1
    | 1 => .copy 2 0 2
    | 2 => .literal 5 0 3
    | 3 => .natural 5 1 4
    | 4 => .natural 6 2 5
    | 5 => .naturalLess 3 4 6 17
    | 6 => .naturalArithmetic .mul 8 6 3 7
    | 7 => .naturalArithmetic .add 8 8 7 8
    | 8 => .naturalArithmetic .add 8 8 5 9
    | 9 => .naturalArithmetic .add 9 8 5 10
    | 10 => .naturalArithmetic .mul 10 8 9 11
    | 11 => .castNatural 4 10 12
    | 12 => .arithmetic .mul 3 0 1 13
    | 13 => .arithmetic .div 3 3 4 14
    | 14 => .arithmetic .sub 0 5 3 15
    | 15 => .arithmetic .add 2 2 0 16
    | 16 => .naturalArithmetic .add 3 3 5 5
    | _ => .halt 0

instance taylorProgram_realRegisters : NeZero taylorProgram.realRegisters :=
  ⟨by change (6 : ℕ) ≠ 0; decide⟩

theorem taylor_state_ext {s t : MachineState taylorProgram}
    (hpc : s.pc = t.pc) (hr : s.reals = t.reals) (hn : s.naturals = t.naturals)
    (hm : s.memory = t.memory) (hp : s.precision = t.precision)
    (hb : s.usedBits = t.usedBits) (hs : s.status = t.status) : s = t := by
  cases s
  cases t
  simp_all

structure TaylorReady (s : MachineState taylorProgram) (b J offset j : ℕ) : Prop where
  pc : s.pc = 5
  status : s.status = .running
  precision : s.precision = some b
  count : s.naturals 4 = J
  index : s.naturals 3 = j
  one : s.naturals 5 = 1
  two : s.naturals 6 = 2
  offset : s.naturals 7 = offset
  zero : realValue (s.reals 5) = 0

@[expose] noncomputable def taylorIteration (s : MachineState taylorProgram) (b offset j : ℕ) :
    MachineState taylorProgram :=
  let a := 2 * j + offset + 1
  let den := roundBits b ((a * (a + 1) : ℕ) : ℝ)
  let prod := roundBits b (realValue (s.reals 0) * realValue (s.reals 1))
  let quot := roundBits b (realValue prod / realValue den)
  let term := roundBits b (0 - realValue quot)
  let sum := roundBits b (realValue (s.reals 2) + realValue term)
  { s with
    pc := 5
    reals := Function.update (Function.update (Function.update (Function.update
      s.reals 4 den) 3 quot) 0 term) 2 sum
    naturals := Function.update (Function.update (Function.update (Function.update
      s.naturals 8 a) 9 (a + 1)) 10 (a * (a + 1))) 3 (j + 1) }

@[expose] noncomputable def taylorPrefix (s : MachineState taylorProgram) (b offset j : ℕ) :
    MachineState taylorProgram :=
  let a := 2 * j + offset + 1
  { s with
    pc := 12
    reals := Function.update s.reals 4 (roundBits b ((a * (a + 1) : ℕ) : ℝ))
    naturals := Function.update (Function.update (Function.update
      s.naturals 8 a) 9 (a + 1)) 10 (a * (a + 1)) }

theorem taylor_prefix_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState taylorProgram) (b J offset j : ℕ) (h : TaylorReady s b J offset j)
    (hj : j < J) :
    runFrom taylorProgram A tape s 7 = taylorPrefix s b offset j := by
  apply taylor_state_ext
  all_goals simp [runFrom, transition, taylorProgram, naturalOperation, realOperation,
    h.pc, h.status, h.precision, h.count, h.index, h.one, h.two, h.offset,
    hj, taylorPrefix]

theorem taylor_suffix_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState taylorProgram) (b J offset j : ℕ) (h : TaylorReady s b J offset j)
    (hden : realValue (roundBits b ((((2 * j + offset + 1) * (2 * j + offset + 1 + 1) : ℕ)) : ℝ)) ≠ 0) :
    runFrom taylorProgram A tape (taylorPrefix s b offset j) 5 = taylorIteration s b offset j := by
  push_cast at hden
  apply taylor_state_ext
  all_goals simp [runFrom, transition, taylorProgram, naturalOperation, realOperation,
    taylorPrefix, taylorIteration, h.status, h.precision, h.index, h.one, h.two,
    h.offset, h.zero, hden]

theorem taylor_iteration_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState taylorProgram) (b J offset j : ℕ) (h : TaylorReady s b J offset j)
    (hj : j < J)
    (hden : realValue (roundBits b ((((2 * j + offset + 1) * (2 * j + offset + 1 + 1) : ℕ)) : ℝ)) ≠ 0) :
    runFrom taylorProgram A tape s 12 = taylorIteration s b offset j := by
  rw [show 12 = 7 + 5 by omega, runFrom_add, taylor_prefix_steps A tape s b J offset j h hj]
  exact taylor_suffix_steps A tape s b J offset j h hden

theorem taylor_iteration_ready (s : MachineState taylorProgram) (b J offset j : ℕ)
    (h : TaylorReady s b J offset j) :
    TaylorReady (taylorIteration s b offset j) b J offset (j + 1) := by
  constructor <;> simp [taylorIteration, taylorProgram, h.status, h.precision,
    h.count, h.one, h.two, h.offset, h.zero, Fin.ext_iff]

@[expose] noncomputable def taylorInitialize (s : MachineState taylorProgram) (b : ℕ) :
    MachineState taylorProgram :=
  { s with
    pc := 5
    reals := Function.update (Function.update s.reals 2 (s.reals 0)) 5 (roundBits b 0)
    naturals := Function.update (Function.update (Function.update s.naturals 3 0) 5 1) 6 2 }

theorem taylor_initialize_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState taylorProgram) (b : ℕ) (hpc : s.pc = 0)
    (hs : s.status = .running) (hb : s.precision = some b) :
    runFrom taylorProgram A tape s 5 = taylorInitialize s b := by
  apply taylor_state_ext
  all_goals simp [runFrom, transition, taylorProgram, hpc, hs, hb, taylorInitialize]

theorem taylor_initialize_ready (s : MachineState taylorProgram) (b J offset : ℕ)
    (hs : s.status = .running) (hb : s.precision = some b)
    (hJ : s.naturals 4 = J) (hoffset : s.naturals 7 = offset) :
    TaylorReady (taylorInitialize s b) b J offset 0 := by
  constructor <;> simp [taylorInitialize, taylorProgram, hs, hb, hJ, hoffset,
    roundBits, realValue, floatZero, Fin.ext_iff]

@[expose] def taylorReturn (s : MachineState taylorProgram) : MachineState taylorProgram :=
  { s with pc := 17 }

theorem taylor_return_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState taylorProgram) (b J offset j : ℕ) (h : TaylorReady s b J offset j)
    (hj : J ≤ j) : runFrom taylorProgram A tape s 1 = taylorReturn s := by
  apply taylor_state_ext
  all_goals simp [runFrom, transition, taylorProgram, h.pc, h.status, h.count, h.index,
    not_lt_of_ge hj, taylorReturn]

end SchurFormal.SamplerTaylorVM
