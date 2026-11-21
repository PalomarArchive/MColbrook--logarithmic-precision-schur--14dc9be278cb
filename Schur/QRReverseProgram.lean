module

public import Schur.StoredSign
public import Schur.ExecutionComposition
public import Mathlib.Tactic

/-! Reverse strided complex buffers with an optional exact stored conjugation.
Only two scalar cells are stored per vector entry. -/

public section
namespace SchurFormal.QRReverseVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def reverseProgram : Program where
  extraLabels := 25
  realRegisters := 3
  extraNaturals := 13
  literals := 1
  constants := fun _ => 0
  code pc := match pc.val with
    | 0 => .natural 10 0 1
    | 1 => .natural 11 1 2
    | 2 => .natural 9 0 3
    | 3 => .literal 2 0 4
    | 4 => .naturalLess 9 3 5 25
    | 5 => .naturalArithmetic .sub 13 3 11 6
    | 6 => .naturalArithmetic .sub 13 13 9 7
    | 7 => .naturalArithmetic .mul 14 13 5 8
    | 8 => .naturalArithmetic .add 14 4 14 9
    | 9 => .load 0 14 10
    | 10 => .naturalArithmetic .add 14 14 11 11
    | 11 => .load 1 14 12
    | 12 => .naturalEqual 8 10 14 13
    | 13 => .arithmetic .sub 1 2 1 14
    | 14 => .naturalArithmetic .mul 15 9 7 15
    | 15 => .naturalArithmetic .add 15 6 15 16
    | 16 => .store 15 0 17
    | 17 => .naturalArithmetic .add 15 15 11 18
    | 18 => .store 15 1 19
    | 19 => .naturalArithmetic .add 9 9 11 4
    | _ => .halt 0

instance reverseProgram_reals : NeZero reverseProgram.realRegisters := ⟨by decide⟩
instance reverseProgram_literals : NeZero reverseProgram.literals := ⟨by decide⟩

theorem reverse_state_ext {s t : MachineState reverseProgram}
    (hpc : s.pc = t.pc) (hr : s.reals = t.reals) (hn : s.naturals = t.naturals)
    (hm : s.memory = t.memory) (hp : s.precision = t.precision)
    (hb : s.usedBits = t.usedBits) (hs : s.status = t.status) : s = t := by
  cases s
  cases t
  simp_all

@[expose] def reverseCost (mode : ℕ) : ℕ := if mode=0 then 15 else 16

@[expose] noncomputable def reverseImag (b mode : ℕ) (x : BinaryFloat) : BinaryFloat :=
  if mode=0 then x else roundBits b (-realValue x)

structure ReverseReady (s : MachineState reverseProgram)
    (b width src srcStride dst dstStride mode i : ℕ) : Prop where
  pc : s.pc = 4
  status : s.status = .running
  precision : s.precision = some b
  width : s.naturals 3 = width
  src : s.naturals 4 = src
  srcStride : s.naturals 5 = srcStride
  dst : s.naturals 6 = dst
  dstStride : s.naturals 7 = dstStride
  mode : s.naturals 8 = mode
  index : s.naturals 9 = i
  zero : s.naturals 10 = 0
  one : s.naturals 11 = 1
  realZero : realValue (s.reals 2) = 0

@[expose] noncomputable def reverseIteration (s : MachineState reverseProgram)
    (b width src srcStride dst dstStride mode i : ℕ) : MachineState reverseProgram :=
  let r := width-1-i
  let sr := src+srcStride*r
  let dr := dst+dstStride*i
  let xr := s.memory sr
  let xi := reverseImag b mode (s.memory (sr+1))
  { s with
    pc := 4
    reals := Function.update (Function.update s.reals 0 xr) 1 xi
    naturals := Function.update (Function.update (Function.update
      (Function.update s.naturals 13 r) 14 (sr+1)) 15 (dr+1)) 9 (i+1)
    memory := Function.update (Function.update s.memory dr xr) (dr+1) xi }

theorem reverse_iteration_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState reverseProgram) (b width src srcStride dst dstStride mode i : ℕ)
    (h : ReverseReady s b width src srcStride dst dstStride mode i) (hi : i < width) :
    runFrom reverseProgram A tape s (reverseCost mode) =
      reverseIteration s b width src srcStride dst dstStride mode i := by
  by_cases hm : mode=0
  · apply reverse_state_ext
    all_goals simp [reverseCost, hm, runFrom, transition, reverseProgram, reverseIteration,
      reverseImag, h.pc, h.status, h.precision, h.width, h.src, h.srcStride, h.dst, h.dstStride,
      h.mode, h.index, h.zero, h.one, h.realZero, hi, naturalOperation, realOperation,
      Nat.mul_comm, Nat.add_assoc]
  · apply reverse_state_ext
    all_goals simp [reverseCost, hm, runFrom, transition, reverseProgram, reverseIteration,
      reverseImag, h.pc, h.status, h.precision, h.width, h.src, h.srcStride, h.dst, h.dstStride,
      h.mode, h.index, h.zero, h.one, h.realZero, hi, naturalOperation, realOperation,
      Nat.mul_comm, Nat.add_assoc]

theorem reverse_iteration_ready (s : MachineState reverseProgram)
    (b width src srcStride dst dstStride mode i : ℕ)
    (h : ReverseReady s b width src srcStride dst dstStride mode i) :
    ReverseReady (reverseIteration s b width src srcStride dst dstStride mode i)
      b width src srcStride dst dstStride mode (i+1) := by
  constructor <;>
    simp [reverseIteration, reverseProgram, h.status, h.precision, h.width, h.src, h.srcStride,
      h.dst, h.dstStride, h.mode, h.zero, h.one, h.realZero]

theorem reverse_iteration_metadata (s : MachineState reverseProgram)
    (b width src srcStride dst dstStride mode i : ℕ) :
    (reverseIteration s b width src srcStride dst dstStride mode i).precision = s.precision ∧
      (reverseIteration s b width src srcStride dst dstStride mode i).usedBits = s.usedBits :=
  ⟨rfl, rfl⟩

@[expose] noncomputable def reverseInitialize (s : MachineState reverseProgram) (b : ℕ) :
    MachineState reverseProgram :=
  { s with
    pc := 4
    reals := Function.update s.reals 2 (roundBits b 0)
    naturals := Function.update (Function.update (Function.update s.naturals 10 0) 11 1) 9 0 }

theorem reverse_initialize_steps {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState reverseProgram) (b : ℕ)
    (hpc : s.pc = 0) (hs : s.status = .running) (hp : s.precision = some b) :
    runFrom reverseProgram A tape s 4 = reverseInitialize s b := by
  apply reverse_state_ext
  all_goals simp [runFrom, transition, reverseProgram, reverseInitialize, hpc, hs, hp]

theorem reverse_initialize_ready (s : MachineState reverseProgram)
    (b width src srcStride dst dstStride mode : ℕ)
    (hs : s.status = .running) (hp : s.precision = some b)
    (hw : s.naturals 3 = width) (hsrc : s.naturals 4 = src)
    (hss : s.naturals 5 = srcStride) (hdst : s.naturals 6 = dst)
    (hds : s.naturals 7 = dstStride) (hm : s.naturals 8 = mode) :
    ReverseReady (reverseInitialize s b) b width src srcStride dst dstStride mode 0 := by
  constructor <;>
    simp [reverseInitialize, reverseProgram, hs, hp, hw, hsrc, hss, hdst, hds, hm,
      roundBits, realValue, floatZero]

end SchurFormal.QRReverseVM
