module

public import Schur.HouseholderNorm
public import Schur.ExecutionComposition
public import Mathlib.Tactic

/-! An actual ascending complex norm kernel over an interleaved Float buffer.
The input dimension is independent of the runtime vector length. -/

public section
namespace SchurFormal.QRNormVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def normProgram : Program where
  extraLabels := 16
  realRegisters := 7
  extraNaturals := 6
  literals := 1
  constants := fun _ => 0
  code pc := match pc.val with
    | 0 => .natural 5 0 1
    | 1 => .natural 6 2 2
    | 2 => .natural 7 1 3
    | 3 => .literal 0 0 4
    | 4 => .naturalLess 5 3 5 15
    | 5 => .naturalArithmetic .mul 8 5 6 6
    | 6 => .naturalArithmetic .add 8 4 8 7
    | 7 => .load 1 8 8
    | 8 => .naturalArithmetic .add 8 8 7 9
    | 9 => .load 2 8 10
    | 10 => .arithmetic .mul 3 1 1 11
    | 11 => .arithmetic .mul 4 2 2 12
    | 12 => .arithmetic .add 5 3 4 13
    | 13 => .arithmetic .add 0 0 5 14
    | 14 => .naturalArithmetic .add 5 5 7 4
    | 15 => .squareRoot 6 0 16
    | _ => .halt 0

instance normProgram_reals : NeZero normProgram.realRegisters := ⟨by decide⟩
instance normProgram_literals : NeZero normProgram.literals := ⟨by decide⟩

theorem norm_state_ext {s t : MachineState normProgram}
    (hpc : s.pc = t.pc) (hr : s.reals = t.reals) (hn : s.naturals = t.naturals)
    (hm : s.memory = t.memory) (hp : s.precision = t.precision)
    (hb : s.usedBits = t.usedBits) (hs : s.status = t.status) : s = t := by
  cases s
  cases t
  simp_all

structure NormReady (s : MachineState normProgram) (b width base i : ℕ) : Prop where
  pc : s.pc = 4
  status : s.status = .running
  precision : s.precision = some b
  width : s.naturals 3 = width
  base : s.naturals 4 = base
  index : s.naturals 5 = i
  two : s.naturals 6 = 2
  one : s.naturals 7 = 1

@[expose] noncomputable def normMemoryVector (memory : ℕ → BinaryFloat)
    (base i : ℕ) : ℂ :=
  ⟨realValue (memory (base+2*i)), realValue (memory (base+2*i+1))⟩

@[expose] noncomputable def normIteration (s : MachineState normProgram)
    (b base i : ℕ) : MachineState normProgram :=
  let zr := s.memory (base+2*i)
  let zi := s.memory (base+2*i+1)
  let pr := roundBits b (realValue zr*realValue zr)
  let pi := roundBits b (realValue zi*realValue zi)
  let ab := roundBits b (realValue pr+realValue pi)
  let acc := roundBits b (realValue (s.reals 0)+realValue ab)
  { s with
    pc := 4
    reals := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update s.reals 1 zr) 2 zi) 3 pr) 4 pi) 5 ab) 0 acc
    naturals := Function.update (Function.update s.naturals 8 (base+2*i+1)) 5 (i+1) }

theorem norm_iteration_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normProgram) (b width base i : ℕ)
    (h : NormReady s b width base i) (hi : i < width) :
    runFrom normProgram A tape s 11 = normIteration s b base i := by
  apply norm_state_ext
  all_goals simp [runFrom, transition, normProgram, h.pc, h.status, h.precision,
    h.width, h.base, h.index, h.two, h.one, hi, normIteration,
    realOperation, naturalOperation, Nat.mul_comm, Nat.add_assoc]

theorem norm_iteration_ready (s : MachineState normProgram) (b width base i : ℕ)
    (h : NormReady s b width base i) :
    NormReady (normIteration s b base i) b width base (i+1) := by
  constructor <;>
    simp [normIteration, normProgram, h.status, h.precision, h.width, h.base, h.two, h.one]

theorem norm_iteration_metadata (s : MachineState normProgram) (b base i : ℕ) :
    (normIteration s b base i).memory = s.memory ∧
      (normIteration s b base i).precision = s.precision ∧
      (normIteration s b base i).usedBits = s.usedBits := ⟨rfl, rfl, rfl⟩

@[expose] noncomputable def normInitialize (s : MachineState normProgram) (b : ℕ) :
    MachineState normProgram :=
  { s with
    pc := 4
    reals := Function.update s.reals 0 (roundBits b 0)
    naturals := Function.update (Function.update (Function.update s.naturals 5 0) 6 2) 7 1 }

theorem norm_initialize_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normProgram) (b : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b) :
    runFrom normProgram A tape s 4 = normInitialize s b := by
  apply norm_state_ext
  all_goals simp [runFrom, transition, normProgram, hpc, hs, hp, normInitialize]

theorem norm_initialize_ready (s : MachineState normProgram) (b width base : ℕ)
    (hs : s.status = .running) (hp : s.precision = some b)
    (hm : s.naturals 3 = width) (ha : s.naturals 4 = base) :
    NormReady (normInitialize s b) b width base 0 := by
  constructor <;> simp [normInitialize, normProgram, hs, hp, hm, ha]

end SchurFormal.QRNormVM
