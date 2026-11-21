module

public import Schur.MatrixMultiplyKernel
public import Schur.ExecutionComposition

public section
namespace SchurFormal.MultiplyVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def returnMatrixState (s : MachineState multiplyProgram) : MachineState multiplyProgram :=
  {s with pc := 80}

theorem return_matrix_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState multiplyProgram) (b n a c out : ℕ)
    (h : RowReady s b n a c out n) :
    runFrom multiplyProgram A tape s 1 = returnMatrixState s := by
  apply state_ext
  all_goals simp [runFrom, transition, multiplyProgram, h.pc, h.status, h.order,
    h.row, returnMatrixState]

@[expose] noncomputable def matrixReturnAfter (b n a c out : ℕ)
    (s : MachineState multiplyProgram) : MachineState multiplyProgram :=
  returnMatrixState (rowsAfter b n a c out 0 (initializeMatrixState s) n)

theorem matrix_return_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (b n a c out : ℕ) (s : MachineState multiplyProgram)
    (hpc : s.pc = 0) (hs : s.status = .running) (hb : s.precision = some b)
    (hn : s.naturals 0 = n) (ha : s.naturals 3 = a)
    (hc : s.naturals 4 = c) (ho : s.naturals 5 = out) :
    runFrom multiplyProgram A tape s (24 * n ^ 3 + 13 * n ^ 2 + 4 * n + 5) =
      matrixReturnAfter b n a c out s := by
  have hready := initialize_matrix_ready s b n a c out hs hb hn ha hc ho
  have hstart := initialize_matrix_steps A tape s hpc hs
  have hrows := rows_steps A tape b n a c out 0 n (initializeMatrixState s) hready (by omega)
  have hdone : RowReady (rowsAfter b n a c out 0 (initializeMatrixState s) n)
      b n a c out n := by
    simpa using rowsAfter_ready b n a c out 0 n (initializeMatrixState s) hready
  have hfinish := return_matrix_steps A tape
    (rowsAfter b n a c out 0 (initializeMatrixState s) n) b n a c out hdone
  have hcount : 24 * n ^ 3 + 13 * n ^ 2 + 4 * n + 5 =
      4 + ((24 * n + 13) * n + 4) * n + 1 := by ring
  rw [hcount, runFrom_add, runFrom_add, hstart, hrows, hfinish]
  rfl

theorem matrixReturn_running (b n a c out : ℕ) (s : MachineState multiplyProgram)
    (hs : s.status = .running) (hb : s.precision = some b)
    (hn : s.naturals 0 = n) (ha : s.naturals 3 = a)
    (hc : s.naturals 4 = c) (ho : s.naturals 5 = out) :
    (matrixReturnAfter b n a c out s).status = .running := by
  exact (rowsAfter_ready b n a c out 0 n (initializeMatrixState s)
    (initialize_matrix_ready s b n a c out hs hb hn ha hc ho)).status

theorem matrixReturn_same_data (b n a c out : ℕ) (s : MachineState multiplyProgram) :
    (matrixReturnAfter b n a c out s).reals = (matrixAfter b n a c out s).reals ∧
      (matrixReturnAfter b n a c out s).naturals = (matrixAfter b n a c out s).naturals ∧
      (matrixReturnAfter b n a c out s).memory = (matrixAfter b n a c out s).memory ∧
      (matrixReturnAfter b n a c out s).precision = (matrixAfter b n a c out s).precision ∧
      (matrixReturnAfter b n a c out s).usedBits = (matrixAfter b n a c out s).usedBits :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem matrix_prefix_active {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (b n a c out : ℕ) (s : MachineState multiplyProgram)
    (hpc : s.pc = 0) (hs : s.status = .running) (hb : s.precision = some b)
    (hn : s.naturals 0 = n) (ha : s.naturals 3 = a)
    (hc : s.naturals 4 = c) (ho : s.naturals 5 = out) :
    ∀ i < 24 * n ^ 3 + 13 * n ^ 2 + 4 * n + 5,
      (runFrom multiplyProgram A tape s i).pc ≠ 80 := by
  have hret := matrix_return_steps A tape b n a c out s hpc hs hb hn ha hc ho
  have hr : (runFrom multiplyProgram A tape s
      (24 * n ^ 3 + 13 * n ^ 2 + 4 * n + 5)).status = .running := by
    rw [hret]
    exact matrixReturn_running b n a c out s hs hb hn ha hc ho
  exact runFrom_prefix_avoids_halt A tape s _ hr 80 5 rfl

end SchurFormal.MultiplyVM
