module

public import Schur.MatrixMultiplyProgram

/-! Outer-loop refinement for the concrete finite multiplication program. -/

public section

namespace SchurFormal.MultiplyVM

open SchurFormal.Operational

set_option backward.isDefEq.respectTransparency false

structure EntryReady (s : MachineState multiplyProgram) (b n a c out i j : ℕ) : Prop where
  pc : s.pc = 6
  status : s.status = .running
  precision : s.precision = some b
  order : s.naturals 0 = n
  leftBase : s.naturals 3 = a
  rightBase : s.naturals 4 = c
  outputBase : s.naturals 5 = out
  row : s.naturals 6 = i
  column : s.naturals 7 = j
  zero : s.naturals 9 = 0
  one : s.naturals 10 = 1
  two : s.naturals 11 = 2

@[expose] noncomputable def startEntryState (s : MachineState multiplyProgram) (b n : ℕ) :
    MachineState multiplyProgram :=
  { s with
    pc := 10
    reals := Function.update (Function.update s.reals 10 (roundBits b 0)) 11 (roundBits b 0)
    naturals := Function.update s.naturals 8 n }

@[expose] def exitDotState (s : MachineState multiplyProgram) : MachineState multiplyProgram :=
  { s with pc := 60 }

@[expose] def storeEntryState (s : MachineState multiplyProgram) (n out i j : ℕ) :
    MachineState multiplyProgram :=
  { s with
    pc := 6
    naturals := Function.update (Function.update (Function.update s.naturals
      12 (n * i + j)) 13 (address out n i j + 1)) 7 (j + 1)
    memory := Function.update (Function.update s.memory (address out n i j) (s.reals 10))
      (address out n i j + 1) (s.reals 11) }

set_option maxRecDepth 65536 in
theorem start_entry_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState multiplyProgram) (b n j : ℕ)
    (hpc : s.pc = 6) (hs : s.status = .running) (hp : s.precision = some b)
    (hn : s.naturals 0 = n) (hj : s.naturals 7 = j) (hzero : s.naturals 9 = 0)
    (hjn : j < n) :
    runFrom multiplyProgram A tape s 4 = startEntryState s b n := by
  apply state_ext
  all_goals simp [runFrom, transition, multiplyProgram, naturalOperation,
    hpc, hs, hp, hn, hj, hzero, hjn, startEntryState]

theorem start_entry_ready (s : MachineState multiplyProgram) (b n a c out i j : ℕ)
    (h : EntryReady s b n a c out i j) :
    DotReady (startEntryState s b n) b n a c i j n := by
  rcases h with ⟨hpc, hs, hp, hn, ha, hc, ho, hi, hj, hzero, hone, htwo⟩
  constructor <;> simp [startEntryState, hs, hp, hn, ha, hc, hi, hj, hzero, hone, htwo]

theorem start_entry_accumulator (s : MachineState multiplyProgram) (b n : ℕ) :
    accumulator (startEntryState s b n) = 0 := by
  apply Complex.ext <;> simp [accumulator, startEntryState, roundBits, realValue, floatZero]

theorem dot_exit_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState multiplyProgram) (b n a c i j : ℕ)
    (h : DotReady s b n a c i j 0) :
    runFrom multiplyProgram A tape s 1 = exitDotState s := by
  rcases h with ⟨hpc, hs, hp, hn, ha, hc, hi, hj, hk, hzero, hone, htwo⟩
  simp [runFrom, transition, multiplyProgram, hpc, hs, hk, hzero, exitDotState]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 500000 in
theorem store_entry_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState multiplyProgram) (n out i j : ℕ)
    (hpc : s.pc = 60) (hs : s.status = .running)
    (hn : s.naturals 0 = n) (ho : s.naturals 5 = out)
    (hi : s.naturals 6 = i) (hj : s.naturals 7 = j)
    (hone : s.naturals 10 = 1) (htwo : s.naturals 11 = 2) :
    runFrom multiplyProgram A tape s 8 = storeEntryState s n out i j := by
  apply state_ext
  all_goals simp [runFrom, transition, multiplyProgram, naturalOperation,
    hpc, hs, hn, ho, hi, hj, hone, htwo, storeEntryState, address]

@[expose] noncomputable def entryAfter (b n a c out i j : ℕ)
    (s : MachineState multiplyProgram) : MachineState multiplyProgram :=
  storeEntryState (exitDotState (dotAfter b n a c i j (startEntryState s b n) n)) n out i j

theorem entry_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState multiplyProgram) (b n a c out i j : ℕ)
    (h : EntryReady s b n a c out i j) (hjn : j < n) :
    runFrom multiplyProgram A tape s (24 * n + 13) = entryAfter b n a c out i j s := by
  let t := startEntryState s b n
  let z := dotAfter b n a c i j t n
  have ht : DotReady t b n a c i j n := start_entry_ready s b n a c out i j h
  have hz : DotReady z b n a c i j 0 := dotAfter_ready b n a c i j n t ht
  have hstart : runFrom multiplyProgram A tape s 4 = t :=
    start_entry_steps A tape s b n j h.pc h.status h.precision h.order h.column h.zero hjn
  have hdot : runFrom multiplyProgram A tape t (24 * n) = z := dot_steps A tape b n a c i j n t ht
  have hexit : runFrom multiplyProgram A tape z 1 = exitDotState z :=
    dot_exit_steps A tape z b n a c i j hz
  have hout : z.naturals 5 = out := by
    dsimp [z]
    rw [dotAfter_natural b n a c i j n t 5 (by decide) (by decide) (by decide)]
    exact h.outputBase
  have hstore : runFrom multiplyProgram A tape (exitDotState z) 8 = storeEntryState (exitDotState z) n out i j :=
    store_entry_steps A tape (exitDotState z) n out i j rfl hz.status hz.order hout
      hz.row hz.column hz.one hz.two
  have hsplit : runFrom multiplyProgram A tape s (24 * n + 13) =
      runFrom multiplyProgram A tape (runFrom multiplyProgram A tape
        (runFrom multiplyProgram A tape (runFrom multiplyProgram A tape s 4) (24 * n)) 1) 8 := by
    rw [← runFrom_add, ← runFrom_add, ← runFrom_add]
    congr 1
    omega
  rw [hsplit, hstart, hdot, hexit, hstore]
  rfl

theorem storeEntry_value (s : MachineState multiplyProgram) (n out i j : ℕ) :
    memoryComplex (storeEntryState s n out i j).memory out n i j = accumulator s := by
  have hne : address out n i j ≠ address out n i j + 1 := by omega
  apply Complex.ext <;>
    simp [memoryComplex, storeEntryState, accumulator, Function.update_apply, hne, Ne.symm hne]

theorem entryAfter_value (b n a c out i j : ℕ) (s : MachineState multiplyProgram) :
    memoryComplex (entryAfter b n a c out i j s).memory out n i j =
      roundedDot b (List.ofFn (fun l : Fin n =>
        (memoryComplex s.memory a n i l.val, memoryComplex s.memory c n l.val j))) := by
  rw [entryAfter, storeEntry_value]
  change accumulator (dotAfter b n a c i j (startEntryState s b n) n) = _
  rw [dotAfter_accumulator, start_entry_accumulator, foldEntries_zero_eq_roundedDot]
  rfl

theorem entryAfter_memory_outside (b n a c out i j address' : ℕ)
    (s : MachineState multiplyProgram)
    (hre : address' ≠ address out n i j) (him : address' ≠ address out n i j + 1) :
    (entryAfter b n a c out i j s).memory address' = s.memory address' := by
  simp [entryAfter, storeEntryState, Function.update_apply, hre, him, exitDotState,
    dotAfter_memory, startEntryState]

theorem entryAfter_ready (b n a c out i j : ℕ) (s : MachineState multiplyProgram)
    (h : EntryReady s b n a c out i j) :
    EntryReady (entryAfter b n a c out i j s) b n a c out i (j + 1) := by
  let t := startEntryState s b n
  let z := dotAfter b n a c i j t n
  have hz : DotReady z b n a c i j 0 :=
    dotAfter_ready b n a c i j n t (start_entry_ready s b n a c out i j h)
  have hout : z.naturals 5 = out := by
    dsimp [z]
    rw [dotAfter_natural b n a c i j n t 5 (by decide) (by decide) (by decide)]
    exact h.outputBase
  change EntryReady (storeEntryState (exitDotState z) n out i j) b n a c out i (j + 1)
  constructor <;> simp [storeEntryState, exitDotState, Fin.ext_iff, multiplyProgram,
    hz.status, hz.precision, hz.order, hz.leftBase, hz.rightBase, hout, hz.row,
    hz.zero, hz.one, hz.two]

theorem entryAfter_natural (b n a c out i j : ℕ) (s : MachineState multiplyProgram)
    (reg : Fin (multiplyProgram.extraNaturals + 3))
    (h7 : reg ≠ 7) (h8 : reg ≠ 8) (h12 : reg ≠ 12) (h13 : reg ≠ 13) :
    (entryAfter b n a c out i j s).naturals reg = s.naturals reg := by
  simp only [entryAfter, storeEntryState, Function.update_apply, if_neg h7,
    if_neg h13, if_neg h12, exitDotState]
  rw [dotAfter_natural b n a c i j n (startEntryState s b n) reg h8 h12 h13]
  simp [startEntryState, h8]

end SchurFormal.MultiplyVM
