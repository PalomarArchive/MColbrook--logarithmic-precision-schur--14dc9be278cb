module

public import Schur.CopyMemory

public section
namespace SchurFormal.CopyVM
open SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def CopyOutside (c : Config) (a : ℕ) : Prop :=
  ∀ i<c.rows,∀ j<c.cols,a≠targetAddress c i j ∧ a≠targetAddress c i j+1

theorem columnsAfter_memory_outside (s : MachineState copyProgram) (c : Config)
    (i j k a : ℕ) (hi : i<c.rows) (hj : j+k≤c.cols) (ha : CopyOutside c a) :
    (columnsAfter s c i j k).memory a=s.memory a := by
  induction k generalizing s j with
  | zero => rfl
  | succ k ih =>
    change (columnsAfter (cfgEntryAfter s c i j) c i (j+1) k).memory a=s.memory a
    rw [ih _ _ (by omega)]
    exact entryAfter_memory_outside s c i j a (ha i hi j (by omega)).1 (ha i hi j (by omega)).2

theorem rowAfter_memory_outside (s : MachineState copyProgram) (c : Config)
    (i a : ℕ) (hi : i<c.rows) (ha : CopyOutside c a) :
    (rowAfter s c i).memory a=s.memory a := by
  exact columnsAfter_memory_outside (rowStartAfter s) c i 0 c.cols a hi (by omega) ha

theorem rowsAfter_memory_outside (s : MachineState copyProgram) (c : Config)
    (i k a : ℕ) (hi : i+k≤c.rows) (ha : CopyOutside c a) :
    (rowsAfter s c i k).memory a=s.memory a := by
  induction k generalizing s i with
  | zero => rfl
  | succ k ih =>
    change (rowsAfter (rowAfter s c i) c (i+1) k).memory a=s.memory a
    rw [ih _ _ (by omega)]
    exact rowAfter_memory_outside s c i a (by omega) ha

theorem copyAfter_memory_outside (s : MachineState copyProgram) (c : Config)
    (a : ℕ) (ha : CopyOutside c a) : (copyAfter s c).memory a=s.memory a := by
  exact rowsAfter_memory_outside (setupAfter s) c 0 c.rows a (by omega) ha

theorem copy_program_memory_outside {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState copyProgram) (c : Config) (h : Inputs s c) (hpc : s.pc=0)
    (a : ℕ) (ha : CopyOutside c a) :
    (runFrom copyProgram A tape s ((20*c.cols+4)*c.rows+5)).memory a=s.memory a := by
  rw [copy_steps A tape s c h hpc]
  exact copyAfter_memory_outside s c a ha

end SchurFormal.CopyVM
