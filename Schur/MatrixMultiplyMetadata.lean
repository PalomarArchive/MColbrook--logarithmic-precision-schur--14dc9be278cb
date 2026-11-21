module
public import Schur.MatrixMultiplyReturn
public section
namespace SchurFormal.MultiplyVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem dotAfter_metadata (b n a c i j k : ℕ) (s : MachineState multiplyProgram) :
    (dotAfter b n a c i j s k).precision=s.precision ∧
      (dotAfter b n a c i j s k).usedBits=s.usedBits := by
  induction k generalizing s with
  | zero=>exact ⟨rfl,rfl⟩
  | succ k ih=>simpa only [dotAfter,innerAfter] using ih (innerAfter s b n a c i j k)

theorem entryAfter_metadata (b n a c out i j : ℕ) (s : MachineState multiplyProgram) :
    (entryAfter b n a c out i j s).precision=s.precision ∧
      (entryAfter b n a c out i j s).usedBits=s.usedBits := by
  simpa only [entryAfter,storeEntryState,exitDotState,startEntryState] using
    dotAfter_metadata b n a c i j n (startEntryState s b n)

theorem columnsAfter_metadata (b n a c out i j k : ℕ) (s : MachineState multiplyProgram) :
    (columnsAfter b n a c out i j s k).precision=s.precision ∧
      (columnsAfter b n a c out i j s k).usedBits=s.usedBits := by
  induction k generalizing s j with
  | zero=>exact ⟨rfl,rfl⟩
  | succ k ih=>
    have h:=ih (j+1) (entryAfter b n a c out i j s)
    exact ⟨h.1.trans (entryAfter_metadata b n a c out i j s).1,
      h.2.trans (entryAfter_metadata b n a c out i j s).2⟩

theorem rowAfter_metadata (b n a c out i : ℕ) (s : MachineState multiplyProgram) :
    (rowAfter b n a c out i s).precision=s.precision ∧
      (rowAfter b n a c out i s).usedBits=s.usedBits := by
  simpa only [rowAfter,finishRowState,startRowState] using
    columnsAfter_metadata b n a c out i 0 n (startRowState s)

theorem rowsAfter_metadata (b n a c out i k : ℕ) (s : MachineState multiplyProgram) :
    (rowsAfter b n a c out i s k).precision=s.precision ∧
      (rowsAfter b n a c out i s k).usedBits=s.usedBits := by
  induction k generalizing s i with
  | zero=>exact ⟨rfl,rfl⟩
  | succ k ih=>
    have h:=ih (i+1) (rowAfter b n a c out i s)
    exact ⟨h.1.trans (rowAfter_metadata b n a c out i s).1,
      h.2.trans (rowAfter_metadata b n a c out i s).2⟩

theorem matrixReturn_metadata (b n a c out : ℕ) (s : MachineState multiplyProgram) :
    (matrixReturnAfter b n a c out s).precision=s.precision ∧
      (matrixReturnAfter b n a c out s).usedBits=s.usedBits := by
  simpa only [matrixReturnAfter,returnMatrixState,initializeMatrixState] using
    rowsAfter_metadata b n a c out 0 n (initializeMatrixState s)

theorem matrix_entry_return_metadata {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState multiplyProgram) (b n a c out : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hn : s.naturals 0=n) (ha : s.naturals 3=a)
    (hc : s.naturals 4=c) (ho : s.naturals 5=out) :
    let result:=runFrom multiplyProgram A tape s (24*n^3+13*n^2+4*n+5)
    result.precision=s.precision ∧ result.usedBits=s.usedBits := by
  rw [matrix_return_steps A tape b n a c out s hpc hs hp hn ha hc ho]
  exact matrixReturn_metadata b n a c out s

end SchurFormal.MultiplyVM
