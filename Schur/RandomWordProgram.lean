module

public import Schur.BitWordArithmetic

public section
namespace SchurFormal.RandomWordVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def wordProgram : Program where
  extraLabels := 15
  realRegisters := 2
  extraNaturals := 7
  literals := 0
  constants := Fin.elim0
  code pc := match pc.val with
    | 0 => .natural 4 0 1
    | 1 => .natural 5 0 2
    | 2 => .natural 6 1 3
    | 3 => .natural 7 0 4
    | 4 => .natural 8 1 5
    | 5 => .natural 9 2 6
    | 6 => .naturalLess 4 3 7 12
    | 7 => .randomBit 8 9
    | 8 => .naturalArithmetic .add 5 5 6 10
    | 9 => .naturalArithmetic .add 5 5 7 10
    | 10 => .naturalArithmetic .mul 6 6 9 11
    | 11 => .naturalArithmetic .add 4 4 8 6
    | 12 => .castNatural 0 5 13
    | 13 => .castNatural 1 6 14
    | 14 => .arithmetic .div 0 0 1 15
    | _ => .halt 5

instance wordProgram_realRegisters : NeZero wordProgram.realRegisters :=
  ⟨by change (2 : ℕ) ≠ 0; decide⟩

theorem word_state_ext {s t : MachineState wordProgram}
    (hpc : s.pc = t.pc) (hr : s.reals = t.reals) (hn : s.naturals = t.naturals)
    (hm : s.memory = t.memory) (hp : s.precision = t.precision)
    (hb : s.usedBits = t.usedBits) (hs : s.status = t.status) : s = t := by
  cases s
  cases t
  simp_all

structure WordReady (s : MachineState wordProgram) (m k w p : ℕ) : Prop where
  pc : s.pc = 6
  status : s.status = .running
  width : s.naturals 3 = m
  index : s.naturals 4 = k
  word : s.naturals 5 = w
  power : s.naturals 6 = p
  zero : s.naturals 7 = 0
  one : s.naturals 8 = 1
  two : s.naturals 9 = 2

@[expose] def wordIteration (s : MachineState wordProgram) (k w p : ℕ) (bit : Bool) :
    MachineState wordProgram :=
  { s with
    pc := 6
    naturals := Function.update (Function.update (Function.update s.naturals
      5 (w + p * bit.toNat)) 6 (p * 2)) 4 (k + 1)
    usedBits := s.usedBits + 1 }

theorem word_iteration_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState wordProgram) (m k w p : ℕ)
    (h : WordReady s m k w p) (hk : k < m) (ht : s.usedBits < cap) :
    runFrom wordProgram A tape s 5 =
      wordIteration s k w p (tape ⟨s.usedBits, ht⟩) := by
  cases hbit : tape ⟨s.usedBits, ht⟩ <;> apply word_state_ext
  all_goals simp [runFrom, transition, wordProgram, naturalOperation,
    h.pc, h.status, h.width, h.index, h.word, h.power, h.zero, h.one, h.two,
    hk, ht, hbit, wordIteration]

theorem word_iteration_ready (s : MachineState wordProgram) (m k w p : ℕ)
    (bit : Bool) (h : WordReady s m k w p) :
    WordReady (wordIteration s k w p bit) m (k + 1) (w + p * bit.toNat) (p * 2) := by
  constructor <;> simp [wordIteration, wordProgram, Fin.ext_iff, h.status,
    h.width, h.zero, h.one, h.two]

@[expose] def wordInitialize (s : MachineState wordProgram) : MachineState wordProgram :=
  { s with
    pc := 6
    naturals := Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update s.naturals
        4 0) 5 0) 6 1) 7 0) 8 1) 9 2 }

theorem word_initialize_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : FairBitTape cap)
    (s : MachineState wordProgram) (hpc : s.pc = 0) (hs : s.status = .running) :
    runFrom wordProgram A tape s 6 = wordInitialize s := by
  apply word_state_ext
  all_goals simp [runFrom, transition, wordProgram, hpc, hs, wordInitialize]

theorem word_initialize_ready (s : MachineState wordProgram) (m : ℕ)
    (hs : s.status = .running) (hm : s.naturals 3 = m) :
    WordReady (wordInitialize s) m 0 0 1 := by
  constructor <;> simp [wordInitialize, wordProgram, Fin.ext_iff, hs, hm]

end SchurFormal.RandomWordVM
