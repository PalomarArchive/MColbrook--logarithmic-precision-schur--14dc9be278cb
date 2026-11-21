module
public import Schur.CopyMemory
public section
namespace SchurFormal.CopyVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem columnsAfter_memory_outside_all (s : MachineState copyProgram) (c : Config)
    (i j k addr : ℕ)
    (h : ∀ v, j ≤ v  →  v<j+k  →  ∀ e : Fin 2, addr ≠ targetAddress c i v+e.val) :
    (columnsAfter s c i j k).memory addr=s.memory addr := by
  induction k generalizing s j with
  | zero => rfl
  | succ k ih =>
    rw [columnsAfter,ih (cfgEntryAfter s c i j) (j+1)
      (by intro v hv hvk e;exact h v (by omega) (by omega) e)]
    exact entryAfter_memory_outside s c i j addr
      (by simpa using h j le_rfl (by omega) 0)
      (by simpa using h j le_rfl (by omega) 1)

theorem rowAfter_memory_outside_all (s : MachineState copyProgram) (c : Config)
    (i addr : ℕ)
    (h : ∀ v, v<c.cols  →  ∀ e : Fin 2, addr ≠ targetAddress c i v+e.val) :
    (rowAfter s c i).memory addr=s.memory addr := by
  change (columnsAfter (rowStartAfter s) c i 0 c.cols).memory addr=_
  exact columnsAfter_memory_outside_all (rowStartAfter s) c i 0 c.cols addr
    (fun v _ hv e=>h v (by simpa only [Nat.zero_add] using hv) e)

theorem rowsAfter_memory_outside_all (s : MachineState copyProgram) (c : Config)
    (i k addr : ℕ)
    (h : ∀ u, i ≤ u  →  u < i + k  →  ∀ v, v<c.cols  → 
      ∀ e : Fin 2, addr ≠ targetAddress c u v+e.val) :
    (rowsAfter s c i k).memory addr=s.memory addr := by
  induction k generalizing s i with
  | zero => rfl
  | succ k ih =>
    rw [rowsAfter,ih (rowAfter s c i) (i+1)
      (by intro u hu huk v hv e;exact h u (by omega) (by omega) v hv e)]
    exact rowAfter_memory_outside_all s c i addr
      (fun v hv e=>h i le_rfl (by omega) v hv e)

theorem copyAfter_memory_outside_all (s : MachineState copyProgram) (c : Config)
    (addr : ℕ)
    (h : ∀ u, u<c.rows  →  ∀ v, v<c.cols  → 
      ∀ e : Fin 2, addr ≠ targetAddress c u v+e.val) :
    (copyAfter s c).memory addr=s.memory addr := by
  exact rowsAfter_memory_outside_all (setupAfter s) c 0 c.rows addr
    (fun u _ hu v hv e=>h u (by simpa only [Nat.zero_add] using hu) v hv e)

theorem copy_program_memory_outside_all {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState copyProgram) (c : Config) (h : Inputs s c) (hpc : s.pc=0)
    (addr : ℕ)
    (hout : ∀ u, u<c.rows  →  ∀ v, v<c.cols  → 
      ∀ e : Fin 2, addr ≠ targetAddress c u v+e.val) :
    (runFrom copyProgram A tape s ((20*c.cols+4)*c.rows+5)).memory addr=
      s.memory addr := by
  rw [copy_steps A tape s c h hpc]
  exact copyAfter_memory_outside_all s c addr hout

end SchurFormal.CopyVM
