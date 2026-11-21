module

public import Schur.MatrixMultiplyLoops

public section

namespace SchurFormal.MultiplyVM

open SchurFormal.Operational

set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def columnsAfter (b n a c out i : ℕ) :
    ℕ → MachineState multiplyProgram → ℕ → MachineState multiplyProgram
  | _, s, 0 => s
  | j, s, k + 1 => columnsAfter b n a c out i (j + 1)
      (entryAfter b n a c out i j s) k

theorem columnsAfter_ready (b n a c out i j k : ℕ)
    (s : MachineState multiplyProgram) (h : EntryReady s b n a c out i j) :
    EntryReady (columnsAfter b n a c out i j s k) b n a c out i (j + k) := by
  induction k generalizing j s with
  | zero => simpa [columnsAfter] using h
  | succ k ih =>
    simpa [columnsAfter, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (j + 1) (entryAfter b n a c out i j s)
        (entryAfter_ready b n a c out i j s h)

theorem columns_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (b n a c out i j k : ℕ) (s : MachineState multiplyProgram)
    (h : EntryReady s b n a c out i j) (hk : j + k ≤ n) :
    runFrom multiplyProgram A tape s ((24 * n + 13) * k) =
      columnsAfter b n a c out i j s k := by
  induction k generalizing j s with
  | zero => rfl
  | succ k ih =>
    have hj : j < n := by omega
    have htail : (j + 1) + k ≤ n := by omega
    have hcount : (24 * n + 13) * (k + 1) =
        (24 * n + 13) + (24 * n + 13) * k := by ring
    rw [hcount, runFrom_add, entry_steps A tape s b n a c out i j h hj]
    exact ih (j + 1) (entryAfter b n a c out i j s)
      (entryAfter_ready b n a c out i j s h) htail

theorem columnsAfter_natural (b n a c out i j k : ℕ)
    (s : MachineState multiplyProgram) (reg : Fin (multiplyProgram.extraNaturals + 3))
    (h7 : reg ≠ 7) (h8 : reg ≠ 8) (h12 : reg ≠ 12) (h13 : reg ≠ 13) :
    (columnsAfter b n a c out i j s k).naturals reg = s.naturals reg := by
  induction k generalizing j s with
  | zero => rfl
  | succ k ih =>
    rw [columnsAfter, ih, entryAfter_natural b n a c out i j s reg h7 h8 h12 h13]

structure RowReady (s : MachineState multiplyProgram) (b n a c out i : ℕ) : Prop where
  pc : s.pc = 4
  status : s.status = .running
  precision : s.precision = some b
  order : s.naturals 0 = n
  leftBase : s.naturals 3 = a
  rightBase : s.naturals 4 = c
  outputBase : s.naturals 5 = out
  row : s.naturals 6 = i
  zero : s.naturals 9 = 0
  one : s.naturals 10 = 1
  two : s.naturals 11 = 2

@[expose] def startRowState (s : MachineState multiplyProgram) : MachineState multiplyProgram :=
  { s with
    pc := 6
    naturals := Function.update s.naturals 7 0 }

@[expose] def finishRowState (s : MachineState multiplyProgram) (i : ℕ) :
    MachineState multiplyProgram :=
  { s with
    pc := 4
    naturals := Function.update s.naturals 6 (i + 1) }

theorem start_row_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState multiplyProgram) (b n a c out i : ℕ)
    (h : RowReady s b n a c out i) (hi : i < n) :
    runFrom multiplyProgram A tape s 2 = startRowState s := by
  apply state_ext
  all_goals simp [runFrom, transition, multiplyProgram, naturalOperation,
    h.pc, h.status, h.order, h.row, hi, startRowState]

theorem start_row_ready (s : MachineState multiplyProgram) (b n a c out i : ℕ)
    (h : RowReady s b n a c out i) :
    EntryReady (startRowState s) b n a c out i 0 := by
  constructor <;> simp [startRowState, h.status, h.precision, h.order,
    h.leftBase, h.rightBase, h.outputBase, h.row, h.zero, h.one, h.two]

theorem finish_row_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState multiplyProgram) (b n a c out i : ℕ)
    (h : EntryReady s b n a c out i n) :
    runFrom multiplyProgram A tape s 2 = finishRowState s i := by
  apply state_ext
  all_goals simp [runFrom, transition, multiplyProgram, naturalOperation,
    h.pc, h.status, h.order, h.row, h.column, h.one, finishRowState]

theorem finish_row_ready (s : MachineState multiplyProgram) (b n a c out i : ℕ)
    (h : EntryReady s b n a c out i n) :
    RowReady (finishRowState s i) b n a c out (i + 1) := by
  constructor <;> simp [finishRowState, h.status, h.precision, h.order,
    h.leftBase, h.rightBase, h.outputBase, h.zero, h.one, h.two]

@[expose] noncomputable def rowAfter (b n a c out i : ℕ)
    (s : MachineState multiplyProgram) : MachineState multiplyProgram :=
  finishRowState (columnsAfter b n a c out i 0 (startRowState s) n) i

theorem rowAfter_ready (b n a c out i : ℕ) (s : MachineState multiplyProgram)
    (h : RowReady s b n a c out i) :
    RowReady (rowAfter b n a c out i s) b n a c out (i + 1) := by
  apply finish_row_ready
  simpa using columnsAfter_ready b n a c out i 0 n (startRowState s)
    (start_row_ready s b n a c out i h)

theorem row_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (b n a c out i : ℕ) (s : MachineState multiplyProgram)
    (h : RowReady s b n a c out i) (hi : i < n) :
    runFrom multiplyProgram A tape s ((24 * n + 13) * n + 4) =
      rowAfter b n a c out i s := by
  have hstart := start_row_steps A tape s b n a c out i h hi
  have hready := start_row_ready s b n a c out i h
  have hcols := columns_steps A tape b n a c out i 0 n (startRowState s) hready (by omega)
  have hdone : EntryReady (columnsAfter b n a c out i 0 (startRowState s) n)
      b n a c out i n := by
    simpa using columnsAfter_ready b n a c out i 0 n (startRowState s) hready
  have hfinish := finish_row_steps A tape
    (columnsAfter b n a c out i 0 (startRowState s) n) b n a c out i hdone
  have hcount : (24 * n + 13) * n + 4 = 2 + (24 * n + 13) * n + 2 := by omega
  rw [hcount, runFrom_add, runFrom_add, hstart, hcols, hfinish]
  rfl

@[expose] noncomputable def rowsAfter (b n a c out : ℕ) :
    ℕ → MachineState multiplyProgram → ℕ → MachineState multiplyProgram
  | _, s, 0 => s
  | i, s, k + 1 => rowsAfter b n a c out (i + 1) (rowAfter b n a c out i s) k

theorem rowsAfter_ready (b n a c out i k : ℕ) (s : MachineState multiplyProgram)
    (h : RowReady s b n a c out i) :
    RowReady (rowsAfter b n a c out i s k) b n a c out (i + k) := by
  induction k generalizing i s with
  | zero => simpa [rowsAfter] using h
  | succ k ih =>
    simpa [rowsAfter, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      ih (i + 1) (rowAfter b n a c out i s) (rowAfter_ready b n a c out i s h)

theorem rows_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (b n a c out i k : ℕ) (s : MachineState multiplyProgram)
    (h : RowReady s b n a c out i) (hk : i + k ≤ n) :
    runFrom multiplyProgram A tape s (((24 * n + 13) * n + 4) * k) =
      rowsAfter b n a c out i s k := by
  induction k generalizing i s with
  | zero => rfl
  | succ k ih =>
    have hi : i < n := by omega
    have htail : i + 1 + k ≤ n := by omega
    have hcount : ((24 * n + 13) * n + 4) * (k + 1) =
        ((24 * n + 13) * n + 4) + ((24 * n + 13) * n + 4) * k := by ring
    rw [hcount, runFrom_add, row_steps A tape b n a c out i s h hi]
    exact ih (i + 1) (rowAfter b n a c out i s) (rowAfter_ready b n a c out i s h) htail

@[expose] def initializeMatrixState (s : MachineState multiplyProgram) :
    MachineState multiplyProgram :=
  { s with
    pc := 4
    naturals := Function.update (Function.update (Function.update
      (Function.update s.naturals 9 0) 10 1) 11 2) 6 0 }

@[expose] def haltMatrixState (s : MachineState multiplyProgram) (out : ℕ) :
    MachineState multiplyProgram :=
  { s with
    pc := 80
    status := .halted out }

theorem initialize_matrix_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState multiplyProgram) (hpc : s.pc = 0) (hs : s.status = .running) :
    runFrom multiplyProgram A tape s 4 = initializeMatrixState s := by
  apply state_ext
  all_goals simp [runFrom, transition, multiplyProgram, hpc, hs, initializeMatrixState]

theorem initialize_matrix_ready (s : MachineState multiplyProgram) (b n a c out : ℕ)
    (hs : s.status = .running) (hb : s.precision = some b)
    (hn : s.naturals 0 = n) (ha : s.naturals 3 = a)
    (hc : s.naturals 4 = c) (ho : s.naturals 5 = out) :
    RowReady (initializeMatrixState s) b n a c out 0 := by
  constructor <;> simp [initializeMatrixState, hs, hb, hn, ha, hc, ho]

theorem halt_matrix_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState multiplyProgram) (b n a c out : ℕ)
    (h : RowReady s b n a c out n) :
    runFrom multiplyProgram A tape s 2 = haltMatrixState s out := by
  apply state_ext
  all_goals simp [runFrom, transition, multiplyProgram, h.pc, h.status, h.order,
    h.row, h.outputBase, haltMatrixState]

@[expose] noncomputable def matrixAfter (b n a c out : ℕ)
    (s : MachineState multiplyProgram) : MachineState multiplyProgram :=
  haltMatrixState (rowsAfter b n a c out 0 (initializeMatrixState s) n) out

theorem matrix_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (b n a c out : ℕ) (s : MachineState multiplyProgram)
    (hpc : s.pc = 0) (hs : s.status = .running) (hb : s.precision = some b)
    (hn : s.naturals 0 = n) (ha : s.naturals 3 = a)
    (hc : s.naturals 4 = c) (ho : s.naturals 5 = out) :
    runFrom multiplyProgram A tape s (24 * n ^ 3 + 13 * n ^ 2 + 4 * n + 6) =
      matrixAfter b n a c out s := by
  have hready := initialize_matrix_ready s b n a c out hs hb hn ha hc ho
  have hstart := initialize_matrix_steps A tape s hpc hs
  have hrows := rows_steps A tape b n a c out 0 n (initializeMatrixState s) hready (by omega)
  have hdone : RowReady (rowsAfter b n a c out 0 (initializeMatrixState s) n)
      b n a c out n := by
    simpa using rowsAfter_ready b n a c out 0 n (initializeMatrixState s) hready
  have hfinish := halt_matrix_steps A tape
    (rowsAfter b n a c out 0 (initializeMatrixState s) n) b n a c out hdone
  have hcount : 24 * n ^ 3 + 13 * n ^ 2 + 4 * n + 6 =
      4 + ((24 * n + 13) * n + 4) * n + 2 := by ring
  rw [hcount, runFrom_add, runFrom_add, hstart, hrows, hfinish]
  rfl

theorem matrixAfter_halts (b n a c out : ℕ) (s : MachineState multiplyProgram) :
    (matrixAfter b n a c out s).status = .halted out := rfl

theorem matrix_steps_cubic {n : ℕ} (hn : 0 < n) :
    24 * n ^ 3 + 13 * n ^ 2 + 4 * n + 6 ≤ 47 * n ^ 3 := by
  have h1 : 1 ≤ n := hn
  have h2 : n ≤ n ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_left n h1
  have h3 : n ^ 2 ≤ n ^ 3 := by
    calc
      n ^ 2 = (n ^ 2) * 1 := by simp
      _ ≤ (n ^ 2) * n := Nat.mul_le_mul_left (n ^ 2) h1
      _ = n ^ 3 := by ring
  nlinarith

end SchurFormal.MultiplyVM
