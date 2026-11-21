module

public import Schur.ProgramEmbedding
public import Schur.ComplexRounding
public import Schur.DotProduct
public import Mathlib.Tactic.FinCases

/-! Concrete complex square-matrix multiplication code. The inner dot product
is accumulated from the last column to the first, matching roundedDot's
right fold. The code is independent of matrix order and precision. -/

public section

namespace SchurFormal.MultiplyVM

open SchurFormal.Operational

set_option backward.isDefEq.respectTransparency false

@[expose] def multiplyProgram : Program where
  extraLabels := 80
  realRegisters := 12
  extraNaturals := 13
  literals := 1
  constants := fun _ => 0
  code := fun pc => match pc.val with
    | 0 => .natural 9 0 1
    | 1 => .natural 10 1 2
    | 2 => .natural 11 2 3
    | 3 => .natural 6 0 4
    | 4 => .naturalLess 6 0 5 80
    | 5 => .natural 7 0 6
    | 6 => .naturalLess 7 0 7 75
    | 7 => .naturalArithmetic .add 8 0 9 8
    | 8 => .literal 10 0 9
    | 9 => .literal 11 0 10
    | 10 => .naturalLess 9 8 11 60
    | 11 => .naturalArithmetic .sub 8 8 10 12
    | 12 => .naturalArithmetic .mul 12 0 6 13
    | 13 => .naturalArithmetic .add 12 12 8 14
    | 14 => .naturalArithmetic .mul 13 12 11 15
    | 15 => .naturalArithmetic .add 13 13 3 16
    | 16 => .load 0 13 17
    | 17 => .naturalArithmetic .add 13 13 10 18
    | 18 => .load 1 13 19
    | 19 => .naturalArithmetic .mul 12 0 8 20
    | 20 => .naturalArithmetic .add 12 12 7 21
    | 21 => .naturalArithmetic .mul 13 12 11 22
    | 22 => .naturalArithmetic .add 13 13 4 23
    | 23 => .load 2 13 24
    | 24 => .naturalArithmetic .add 13 13 10 25
    | 25 => .load 3 13 26
    | 26 => .arithmetic .mul 4 0 2 27
    | 27 => .arithmetic .mul 5 0 3 28
    | 28 => .arithmetic .mul 6 1 2 29
    | 29 => .arithmetic .mul 7 1 3 30
    | 30 => .arithmetic .sub 8 4 7 31
    | 31 => .arithmetic .add 9 5 6 32
    | 32 => .arithmetic .add 10 8 10 33
    | 33 => .arithmetic .add 11 9 11 10
    | 60 => .naturalArithmetic .mul 12 0 6 61
    | 61 => .naturalArithmetic .add 12 12 7 62
    | 62 => .naturalArithmetic .mul 13 12 11 63
    | 63 => .naturalArithmetic .add 13 13 5 64
    | 64 => .store 13 10 65
    | 65 => .naturalArithmetic .add 13 13 10 66
    | 66 => .store 13 11 67
    | 67 => .naturalArithmetic .add 7 7 10 6
    | 75 => .naturalArithmetic .add 6 6 10 4
    | _ => .halt 5

instance multiplyProgram_realRegisters_neZero : NeZero multiplyProgram.realRegisters :=
  ⟨by change (12 : ℕ) ≠ 0; decide⟩

@[expose] def address (base n i j : ℕ) : ℕ := (n * i + j) * 2 + base

@[expose] noncomputable def innerReals (b n a c i j k : ℕ)
    (memory : ℕ → BinaryFloat) (old : Fin 12 → BinaryFloat) : Fin 12 → BinaryFloat :=
  let x := memory (address a n i k)
  let xi := memory (address a n i k + 1)
  let y := memory (address c n k j)
  let yi := memory (address c n k j + 1)
  let p := roundBits b (realValue x * realValue y)
  let pi := roundBits b (realValue x * realValue yi)
  let r := roundBits b (realValue xi * realValue y)
  let ri := roundBits b (realValue xi * realValue yi)
  let z := roundBits b (realValue p - realValue ri)
  let zi := roundBits b (realValue pi + realValue r)
  fun reg => match reg.val with
    | 0 => x | 1 => xi | 2 => y | 3 => yi
    | 4 => p | 5 => pi | 6 => r | 7 => ri | 8 => z | 9 => zi
    | 10 => roundBits b (realValue z + realValue (old 10))
    | _ => roundBits b (realValue zi + realValue (old 11))

structure DotReady (s : MachineState multiplyProgram) (b n a c i j k : ℕ) : Prop where
  pc : s.pc = 10
  status : s.status = .running
  precision : s.precision = some b
  order : s.naturals 0 = n
  leftBase : s.naturals 3 = a
  rightBase : s.naturals 4 = c
  row : s.naturals 6 = i
  column : s.naturals 7 = j
  remaining : s.naturals 8 = k
  zero : s.naturals 9 = 0
  one : s.naturals 10 = 1
  two : s.naturals 11 = 2

abbrev InnerReady (s : MachineState multiplyProgram) (b n a c i j k : ℕ) : Prop :=
  DotReady s b n a c i j (k + 1)

@[expose] noncomputable def innerAfter (s : MachineState multiplyProgram)
    (b n a c i j k : ℕ) : MachineState multiplyProgram :=
  { s with
    pc := 10
    reals := innerReals b n a c i j k s.memory s.reals
    naturals := Function.update (Function.update (Function.update s.naturals 8 k)
      12 (n * k + j)) 13 (address c n k j + 1) }

theorem state_ext {P : Program} (s t : MachineState P)
    (hpc : s.pc = t.pc) (hr : s.reals = t.reals) (hv : s.naturals = t.naturals)
    (hm : s.memory = t.memory) (hp : s.precision = t.precision)
    (hb : s.usedBits = t.usedBits) (hs : s.status = t.status) : s = t := by
  cases s
  cases t
  cases hpc
  cases hr
  cases hv
  cases hm
  cases hp
  cases hb
  cases hs
  rfl

@[expose] def decrementState (s : MachineState multiplyProgram) (k : ℕ) :
    MachineState multiplyProgram :=
  { s with pc := 12, naturals := Function.update s.naturals 8 k }

@[expose] def fetchLeftState (s : MachineState multiplyProgram) (n a i k : ℕ) :
    MachineState multiplyProgram :=
  { s with
    pc := 19
    reals := Function.update (Function.update s.reals 0 (s.memory (address a n i k)))
      1 (s.memory (address a n i k + 1))
    naturals := Function.update (Function.update s.naturals 12 (n * i + k))
      13 (address a n i k + 1) }

@[expose] def fetchRightState (s : MachineState multiplyProgram) (n c k j : ℕ) :
    MachineState multiplyProgram :=
  { s with
    pc := 26
    reals := Function.update (Function.update s.reals 2 (s.memory (address c n k j)))
      3 (s.memory (address c n k j + 1))
    naturals := Function.update (Function.update s.naturals 12 (n * k + j))
      13 (address c n k j + 1) }

theorem decrement_steps {inputOrder cap : ℕ} (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap → Bool) (s : MachineState multiplyProgram) (k : ℕ)
    (hpc : s.pc = 10) (hs : s.status = .running)
    (hzero : s.naturals 9 = 0) (hone : s.naturals 10 = 1)
    (hk : s.naturals 8 = k + 1) :
    runFrom multiplyProgram A tape s 2 = decrementState s k := by
  simp [runFrom, transition, multiplyProgram, naturalOperation,
    hpc, hs, hzero, hone, hk, decrementState]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 500000 in
theorem fetch_left_steps {inputOrder cap : ℕ} (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap → Bool) (s : MachineState multiplyProgram) (n a i k : ℕ)
    (hpc : s.pc = 12) (hs : s.status = .running)
    (hn : s.naturals 0 = n) (hi : s.naturals 6 = i) (hk : s.naturals 8 = k)
    (ha : s.naturals 3 = a) (hone : s.naturals 10 = 1) (htwo : s.naturals 11 = 2) :
    runFrom multiplyProgram A tape s 7 = fetchLeftState s n a i k := by
  apply state_ext
  all_goals simp [runFrom, transition, multiplyProgram, naturalOperation,
    hpc, hs, hn, hi, hk, ha, hone, htwo, fetchLeftState, address]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 500000 in
theorem fetch_right_steps {inputOrder cap : ℕ} (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap → Bool) (s : MachineState multiplyProgram) (n c k j : ℕ)
    (hpc : s.pc = 19) (hs : s.status = .running)
    (hn : s.naturals 0 = n) (hk : s.naturals 8 = k) (hj : s.naturals 7 = j)
    (hc : s.naturals 4 = c) (hone : s.naturals 10 = 1) (htwo : s.naturals 11 = 2) :
    runFrom multiplyProgram A tape s 7 = fetchRightState s n c k j := by
  apply state_ext
  all_goals simp [runFrom, transition, multiplyProgram, naturalOperation,
    hpc, hs, hn, hk, hj, hc, hone, htwo, fetchRightState, address]

@[expose] noncomputable def arithmeticReals (b : ℕ) (old : Fin 12 → BinaryFloat) :
    Fin 12 → BinaryFloat :=
  let p := roundBits b (realValue (old 0) * realValue (old 2))
  let pi := roundBits b (realValue (old 0) * realValue (old 3))
  let r := roundBits b (realValue (old 1) * realValue (old 2))
  let ri := roundBits b (realValue (old 1) * realValue (old 3))
  let z := roundBits b (realValue p - realValue ri)
  let zi := roundBits b (realValue pi + realValue r)
  fun reg => match reg.val with
    | 4 => p | 5 => pi | 6 => r | 7 => ri | 8 => z | 9 => zi
    | 10 => roundBits b (realValue z + realValue (old 10))
    | 11 => roundBits b (realValue zi + realValue (old 11))
    | _ => old reg

@[expose] noncomputable def arithmeticState (s : MachineState multiplyProgram) (b : ℕ) :
    MachineState multiplyProgram :=
  { s with pc := 10, reals := arithmeticReals b s.reals }

set_option maxRecDepth 65536 in
set_option maxHeartbeats 500000 in
theorem arithmetic_steps {inputOrder cap : ℕ} (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap → Bool) (s : MachineState multiplyProgram) (b : ℕ)
    (hpc : s.pc = 26) (hs : s.status = .running) (hp : s.precision = some b) :
    runFrom multiplyProgram A tape s 8 = arithmeticState s b := by
  apply state_ext
  all_goals simp [runFrom, transition, multiplyProgram, realOperation,
    hpc, hs, hp, arithmeticState, arithmeticReals]
  all_goals funext reg; fin_cases reg <;>
    simp [Fin.ext_iff]

theorem runFrom_add {inputOrder cap : ℕ} (P : Program)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (k l : ℕ) :
    runFrom P A tape s (k + l) = runFrom P A tape (runFrom P A tape s k) l := by
  induction l with
  | zero => simp [runFrom]
  | succ l ih => rw [Nat.add_succ, runFrom, ih]; rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 500000 in
theorem inner_iteration {inputOrder cap : ℕ} (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap → Bool) (s : MachineState multiplyProgram)
    (b n a c i j k : ℕ) (h : InnerReady s b n a c i j k) :
    runFrom multiplyProgram A tape s 24 = innerAfter s b n a c i j k := by
  rcases h with ⟨hpc, hs, hp, hn, ha, hc, hi, hj, hk, hzero, hone, htwo⟩
  let d := decrementState s k
  let l := fetchLeftState d n a i k
  let r := fetchRightState l n c k j
  have hd : runFrom multiplyProgram A tape s 2 = d :=
    decrement_steps A tape s k hpc hs hzero hone hk
  have hl : runFrom multiplyProgram A tape d 7 = l := by
    apply fetch_left_steps A tape d n a i k <;>
      simp [d, decrementState, hs, hn, hi, ha, hone, htwo]
  have hr : runFrom multiplyProgram A tape l 7 = r := by
    apply fetch_right_steps A tape l n c k j <;>
      simp [l, d, fetchLeftState, decrementState, hs, hn, hj, hc, hone, htwo]
  have har : runFrom multiplyProgram A tape r 8 = arithmeticState r b := by
    apply arithmetic_steps A tape r b <;>
      simp [r, l, d, fetchRightState, fetchLeftState, decrementState, hs, hp]
  have hsplit : runFrom multiplyProgram A tape s 24 =
      runFrom multiplyProgram A tape
        (runFrom multiplyProgram A tape
          (runFrom multiplyProgram A tape (runFrom multiplyProgram A tape s 2) 7) 7) 8 := by
    rw [← runFrom_add, ← runFrom_add, ← runFrom_add]
  rw [hsplit, hd, hl, hr, har]
  apply state_ext
  all_goals simp [arithmeticState, arithmeticReals, r, l, d, fetchRightState,
    fetchLeftState, decrementState, innerAfter, innerReals, Function.update_apply]
  all_goals funext reg; fin_cases reg <;>
    simp [Fin.ext_iff, multiplyProgram]

@[expose] noncomputable def memoryComplex (memory : ℕ → BinaryFloat)
    (base n i j : ℕ) : ℂ :=
  ⟨realValue (memory (address base n i j)), realValue (memory (address base n i j + 1))⟩

@[expose] noncomputable def accumulator (s : MachineState multiplyProgram) : ℂ :=
  ⟨realValue (s.reals 10), realValue (s.reals 11)⟩

@[expose] noncomputable def addEntry (b n a c i j : ℕ)
    (memory : ℕ → BinaryFloat) (k : ℕ) (z : ℂ) : ℂ :=
  roundComplexAdd b z (roundComplexMul b (memoryComplex memory a n i k)
    (memoryComplex memory c n k j))

theorem innerAfter_accumulator (s : MachineState multiplyProgram) (b n a c i j k : ℕ) :
    accumulator (innerAfter s b n a c i j k) = addEntry b n a c i j s.memory k (accumulator s) := by
  apply Complex.ext <;>
    simp [accumulator, innerAfter, innerReals, addEntry, memoryComplex,
      roundComplexAdd, roundComplexMul, roundComplex, sub_eq_add_neg, add_comm]

theorem innerAfter_ready (s : MachineState multiplyProgram) (b n a c i j k : ℕ)
    (h : DotReady s b n a c i j (k + 1)) :
    DotReady (innerAfter s b n a c i j k) b n a c i j k := by
  rcases h with ⟨hpc, hs, hp, hn, ha, hc, hi, hj, hk, hzero, hone, htwo⟩
  constructor <;> simp [innerAfter, Fin.ext_iff, multiplyProgram,
    hs, hp, hn, ha, hc, hi, hj, hzero, hone, htwo]

theorem innerAfter_natural (s : MachineState multiplyProgram) (b n a c i j k : ℕ)
    (reg : Fin (multiplyProgram.extraNaturals + 3))
    (h8 : reg ≠ 8) (h12 : reg ≠ 12) (h13 : reg ≠ 13) :
    (innerAfter s b n a c i j k).naturals reg = s.naturals reg := by
  simp [innerAfter, h8, h12, h13]

@[expose] noncomputable def dotAfter (b n a c i j : ℕ)
    (s : MachineState multiplyProgram) : ℕ → MachineState multiplyProgram
  | 0 => s
  | k + 1 => dotAfter b n a c i j (innerAfter s b n a c i j k) k

theorem dotAfter_ready (b n a c i j k : ℕ) (s : MachineState multiplyProgram)
    (h : DotReady s b n a c i j k) :
    DotReady (dotAfter b n a c i j s k) b n a c i j 0 := by
  induction k generalizing s with
  | zero => exact h
  | succ k ih => exact ih _ (innerAfter_ready s b n a c i j k h)

theorem dotAfter_memory (b n a c i j k : ℕ) (s : MachineState multiplyProgram) :
    (dotAfter b n a c i j s k).memory = s.memory := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => simpa only [dotAfter, innerAfter] using ih (innerAfter s b n a c i j k)

theorem dotAfter_natural (b n a c i j k : ℕ) (s : MachineState multiplyProgram)
    (reg : Fin (multiplyProgram.extraNaturals + 3))
    (h8 : reg ≠ 8) (h12 : reg ≠ 12) (h13 : reg ≠ 13) :
    (dotAfter b n a c i j s k).naturals reg = s.naturals reg := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [dotAfter, ih]
    exact innerAfter_natural s b n a c i j k reg h8 h12 h13

@[expose] noncomputable def foldEntries (b n a c i j : ℕ)
    (memory : ℕ → BinaryFloat) : ℕ → ℂ → ℂ
  | 0, z => z
  | k + 1, z => foldEntries b n a c i j memory k (addEntry b n a c i j memory k z)

theorem dotAfter_accumulator (b n a c i j k : ℕ) (s : MachineState multiplyProgram) :
    accumulator (dotAfter b n a c i j s k) =
      foldEntries b n a c i j s.memory k (accumulator s) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [dotAfter, ih, innerAfter_accumulator]
    rfl

theorem dot_steps {inputOrder cap : ℕ} (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap → Bool) (b n a c i j k : ℕ) (s : MachineState multiplyProgram)
    (h : DotReady s b n a c i j k) :
    runFrom multiplyProgram A tape s (24 * k) = dotAfter b n a c i j s k := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    rw [show 24 * (k + 1) = 24 + 24 * k by omega, runFrom_add,
      inner_iteration A tape s b n a c i j k h]
    exact ih _ (innerAfter_ready s b n a c i j k h)

theorem foldEntries_eq_foldr (b n a c i j k : ℕ) (memory : ℕ → BinaryFloat) (z : ℂ) :
    foldEntries b n a c i j memory k z =
      (List.range k).foldr (fun l acc => addEntry b n a c i j memory l acc) z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    simp only [foldEntries, List.range_succ, List.foldr_append, List.foldr_cons,
      List.foldr_nil, ih]

theorem range_map_eq_ofFn {α : Type*} (k : ℕ) (f : ℕ → α) :
    (List.range k).map f = List.ofFn (fun i : Fin k => f i.val) := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

theorem roundedDot_eq_foldr (b : ℕ) (v : List (ℂ × ℂ)) :
    roundedDot b v =
      v.foldr (fun p acc => roundComplexAdd b acc (roundComplexMul b p.1 p.2)) 0 := by
  induction v with
  | nil => rfl
  | cons p v ih => simp only [roundedDot, List.foldr_cons, ih]

theorem foldEntries_zero_eq_roundedDot (b n a c i j k : ℕ) (memory : ℕ → BinaryFloat) :
    foldEntries b n a c i j memory k 0 =
      roundedDot b (List.ofFn (fun l : Fin k =>
        (memoryComplex memory a n i l.val, memoryComplex memory c n l.val j))) := by
  rw [← range_map_eq_ofFn k (fun l : ℕ =>
    (memoryComplex memory a n i l, memoryComplex memory c n l j))]
  simp only [roundedDot_eq_foldr, List.foldr_map]
  exact foldEntries_eq_foldr b n a c i j k memory 0

end SchurFormal.MultiplyVM
