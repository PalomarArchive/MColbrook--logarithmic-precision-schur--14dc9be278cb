module
public import Schur.LocalSplitAllPathsFrame
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational SchurFormal.LocalSplitWorkspace
set_option autoImplicit false

structure SplitAllPathsReturn (initial current : MachineState splitProgram)
    (b : ℕ) (p : SplitData) (used : ℕ) : Prop where
  pc : current.pc=5999
  status : current.status=.running
  precision : current.precision=some b
  bits : current.usedBits ≤ initial.usedBits+2*p.width*(p.m*p.m)
  flag : current.naturals 134=0 ∨ current.naturals 134=1
  identity : current.naturals 133=0 ∨ current.naturals 133=1
  rank : current.naturals 134=0 → current.naturals 132 ≤ p.m
  entries : used ≤ current.naturals 135 ∧ current.naturals 135 ≤ p.cap
  storage : StorageInvariant current
  memory : ∀a,(a < p.basis ∨ p.basis+2*p.m*p.m ≤ a) →
    (a < p.work ∨ envelope p.work p.m ≤ a) → current.memory a=initial.memory a

theorem split_late_to_all_paths (s t : MachineState splitProgram) (b : ℕ) (p : SplitData)
    (used : ℕ) (hused : used ≤ p.cap) (h : SplitLateReturn s t b p used)
    (hRank : t.naturals 134=0 → s.naturals 132 ≤ p.m) : SplitAllPathsReturn s t b p used := by
  refine ⟨h.pc,h.inputs.status,h.inputs.precision,?_,h.flag,Or.inl h.identity,?_,?_,h.storage,h.memory⟩
  · rw [h.bits];omega
  · intro flag;rw [h.rank];exact hRank flag
  · rw [h.inputs.used];exact ⟨le_rfl,hused⟩

theorem SplitAllPathsReturn.prepend (s t u : MachineState splitProgram)
    (b : ℕ) (p : SplitData) (used : ℕ) (h : SplitAllPathsReturn t u b p used)
    (bits : t.usedBits=s.usedBits)
    (memory : ∀a,(a < p.basis ∨ p.basis+2*p.m*p.m ≤ a) →
      (a < p.work ∨ envelope p.work p.m ≤ a) → t.memory a=s.memory a) :
    SplitAllPathsReturn s u b p used := by
  refine ⟨h.pc,h.status,h.precision,?_,h.flag,h.identity,h.rank,h.entries,h.storage,?_⟩
  · rw [←bits];exact h.bits
  · intro a ha hw;exact (h.memory a ha hw).trans (memory a ha hw)

end SchurFormal.LocalSplitVM
