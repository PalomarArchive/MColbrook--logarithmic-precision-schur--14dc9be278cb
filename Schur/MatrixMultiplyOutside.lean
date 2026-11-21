module
public import Schur.MatrixMultiplyReturn
public section
namespace SchurFormal.MultiplyVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false

theorem entryAfter_memory_outside_interval (b n a c out i j addr : ℕ)
    (s : MachineState multiplyProgram) (hi : i<n) (hj : j<n)
    (haddr : addr<out ∨ out+2*n*n≤addr) :
    (entryAfter b n a c out i j s).memory addr=s.memory addr := by
  obtain ⟨hlo,hhi⟩ := address_bounds (base:=out) hi hj
  apply entryAfter_memory_outside <;> rcases haddr with haddr|haddr <;> omega

theorem columnsAfter_memory_outside_interval (b n a c out i j k addr : ℕ)
    (s : MachineState multiplyProgram) (hi : i<n) (hk : j+k≤n)
    (haddr : addr<out ∨ out+2*n*n≤addr) :
    (columnsAfter b n a c out i j s k).memory addr=s.memory addr := by
  induction k generalizing j s with
  | zero=>rfl
  | succ k ih=>
    change (columnsAfter b n a c out i (j+1) (entryAfter b n a c out i j s) k).memory addr=s.memory addr
    rw [ih (j+1) (entryAfter b n a c out i j s) (by omega)]
    exact entryAfter_memory_outside_interval b n a c out i j addr s hi (by omega) haddr

theorem rowAfter_memory_outside_interval (b n a c out i addr : ℕ)
    (s : MachineState multiplyProgram) (hi : i<n)
    (haddr : addr<out ∨ out+2*n*n≤addr) :
    (rowAfter b n a c out i s).memory addr=s.memory addr := by
  exact columnsAfter_memory_outside_interval b n a c out i 0 n addr (startRowState s) hi (by omega) haddr

theorem rowsAfter_memory_outside_interval (b n a c out i k addr : ℕ)
    (s : MachineState multiplyProgram) (hk : i+k≤n)
    (haddr : addr<out ∨ out+2*n*n≤addr) :
    (rowsAfter b n a c out i s k).memory addr=s.memory addr := by
  induction k generalizing i s with
  | zero=>rfl
  | succ k ih=>
    change (rowsAfter b n a c out (i+1) (rowAfter b n a c out i s) k).memory addr=s.memory addr
    rw [ih (i+1) (rowAfter b n a c out i s) (by omega)]
    exact rowAfter_memory_outside_interval b n a c out i addr s (by omega) haddr

theorem matrixAfter_memory_outside_interval (b n a c out addr : ℕ)
    (s : MachineState multiplyProgram) (haddr : addr<out ∨ out+2*n*n≤addr) :
    (matrixAfter b n a c out s).memory addr=s.memory addr := by
  exact rowsAfter_memory_outside_interval b n a c out 0 n addr (initializeMatrixState s) (by omega) haddr

theorem matrix_return_memory_outside_interval {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (b n a c out addr : ℕ) (s : MachineState multiplyProgram)
    (h : KernelReady s b n a c out) (haddr : addr<out ∨ out+2*n*n≤addr) :
    (runFrom multiplyProgram A tape s (24*n^3+13*n^2+4*n+5)).memory addr=s.memory addr := by
  rw [matrix_return_steps A tape b n a c out s h.pc h.status h.precision h.order h.leftBase h.rightBase h.outputBase]
  exact matrixAfter_memory_outside_interval b n a c out addr s haddr

end SchurFormal.MultiplyVM
