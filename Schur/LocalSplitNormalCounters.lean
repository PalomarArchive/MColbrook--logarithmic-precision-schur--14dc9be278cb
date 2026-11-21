module
public import Schur.LocalSplitAllPathsResult
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational
set_option autoImplicit false

structure SplitNormalCounters (initial current : MachineState splitProgram)
    (p : SplitData) (used : ℕ) : Prop where
  entries : current.naturals 134=0 → current.naturals 135=
    (if current.naturals 132=0 ∨ current.naturals 132=p.m then used else used+p.m*current.naturals 132)
  bits : current.naturals 134=0 → current.usedBits=initial.usedBits+2*p.width*(current.naturals 135-used)

theorem SplitNormalCounters.prepend (s t u : MachineState splitProgram) (p : SplitData) (used : ℕ)
    (h : SplitNormalCounters t u p used) (bits : t.usedBits=s.usedBits) : SplitNormalCounters s u p used :=
  ⟨h.entries,fun flag=>(h.bits flag).trans (by rw [bits])⟩

theorem split_rejected_normal_counters (s t : MachineState splitProgram) (p : SplitData) (used : ℕ)
    (flag : t.naturals 134=1) : SplitNormalCounters s t p used := by
  constructor
  all_goals intro impossible;omega

end SchurFormal.LocalSplitVM
