module
public import Schur.BFSLoopMemoryFrame
public import Schur.BFSLevelSuffixContext
public import Schur.SamplerMatrixValue
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical
set_option backward.isDefEq.respectTransparency false

structure SweepData extends SuffixData where
  snapshot : ℕ
  cells : ℕ
  compact : ℕ
  localBasis : ℕ
  workspace : ℕ

@[expose] def SweepData.buffers (d : SweepData) : SweepBuffers where
  schur:=d.schur
  basis:=d.basis
  frame:=d.frame
  markers:=d.markers
  snapshot:=d.snapshot
  cells:=d.cells

/-- Immutable caller controls. Parent position, rank, random entry count and
partition count are carried separately by the loop invariant. -/
structure SweepContext (k : LocalSplitKernel) (s : MachineState (levelProgram k))
    (p : Controls) (d : SweepData) (horizontal : Bool)
    extends SuffixContext k s p.b d.toSuffixData : Prop where
  snapshot : s.naturals 12=d.snapshot
  cells : s.naturals 13=d.cells
  compact : s.naturals 14=d.compact
  localBasis : s.naturals 15=d.localBasis
  workspace : s.naturals 16=d.workspace
  entryCap : s.naturals 17=p.entryCap
  count : s.naturals 18=p.newtonCount
  width : s.naturals 19=p.wordWidth
  terms : s.naturals 20=p.seriesCount
  ell : s.naturals 21=p.ell
  horizontal : s.naturals 22=if horizontal then 1 else 0
  realTwo : realValue (s.reals 4)=2
  realZero : realValue (s.reals 8)=0
  realOne : realValue (s.reals 9)=1
  logTwo : realValue (s.reals 11)=samplerReducedLog p.b p.seriesCount 2
  pi : realValue (s.reals 12)=samplerRoundedPi p.b p.seriesCount
  magnitude : d.R=p.magnitude

end SchurFormal.BFSLevelVM
