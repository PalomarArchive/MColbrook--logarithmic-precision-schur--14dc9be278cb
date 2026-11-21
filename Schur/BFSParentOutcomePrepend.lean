module
public import Schur.BFSLoadedParentAllPaths
public section
namespace SchurFormal.BFSLevelVM
open Operational SubdivisionValue BFSPhysical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem AllPathParentOutcome.prepend
    (s t u : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (pre rest : List BlockNode) (node : BlockNode)
    (h : AllPathParentOutcome t u p d horizontal pre rest node)
    (start : t.naturals 3=s.naturals 3) (count : t.naturals 8=s.naturals 8)
    (used : t.naturals 7=s.naturals 7) (bits : t.usedBits=s.usedBits) :
    AllPathParentOutcome s u p d horizontal pre rest node := by
  refine ⟨h.status,h.storage,?_⟩
  rcases h.outcome with rejected|normal
  · exact Or.inl rejected
  · right
    simpa only [start,count,used,bits] using normal

#print axioms AllPathParentOutcome.prepend
end SchurFormal.BFSLevelVM
