module
public import Schur.BFSAllPathsSweepComposition
public import Schur.BFSSuffixAllPathsValue
public import Schur.BFSSuffixSweepContext
public section
namespace SchurFormal.BFSLevelVM
open Operational SubdivisionValue BFSPhysical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def ProtectedLevelPrefix (d:SweepData) (a:ℕ):Prop:=
  ProtectedSweepPrefix d a ∧ a<d.snapshot ∧ SuffixOutside d.toSuffixData a

/-- Full metadata and structure needed by the capped repeat controller. -/
structure AllPathsLevelReturn (initial current:MachineState actualLevelProgram)
    (p:Controls) (d:SweepData) (horizontal:Bool) (gridBits:ℕ):Prop where
  pc:current.pc=controlLabel actualLocalSplitKernel 1199 (by decide)
  status:current.status=.running
  precision:current.precision=some p.b
  flag:current.naturals 23=0 ∨ current.naturals 23=1
  counters:CounterFrame actualLocalSplitKernel initial current
  storage:StorageInvariant current
  below:∀a,ProtectedLevelPrefix d a → current.memory a=initial.memory a
  normal:current.naturals 23=0 → ∃nodes:List BlockNode,
    SweepContext actualLocalSplitKernel current p d.swapOutputs horizontal ∧
    MarkerPartition current.memory d.n d.markers nodes ∧
    current.naturals 8=nodes.length ∧ current.naturals 7≤p.entryCap ∧
    current.usedBits=2*p.wordWidth*(current.naturals 7)+gridBits ∧
    (allScalar nodes=true →
      UpperTriangular (MultiplyVM.memoryMatrix d.n (current.naturals 9) current.memory))
  zero:current.naturals 30=0
  one:current.naturals 31=1
  two:current.naturals 29=2

end SchurFormal.BFSLevelVM
