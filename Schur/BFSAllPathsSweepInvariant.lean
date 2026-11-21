module
public import Schur.BFSMarkerPartition
public import Schur.BFSSweepControlFrame
public import Schur.BFSSweepContext
public import Schur.BFSActualPrograms
public section
namespace SchurFormal.BFSLevelVM
open Operational SubdivisionValue BFSPhysical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

structure AllPathsSweepInvariant (initial current:MachineState actualLevelProgram)
    (p:Controls) (d:SweepData) (horizontal:Bool) (old:List BlockNode)
    (gridBits M:ℕ) (pre rest:List BlockNode):Prop where
  context:SweepContext actualLocalSplitKernel current p d horizontal
  pc:current.pc=controlLabel actualLocalSplitKernel 12 (by decide)
  old_decomposition:old=pre++rest
  snapshot:MarkerPartition current.memory d.n d.snapshot old
  start:current.naturals 3=(pre.map BlockNode.order).sum
  refined:∃children:List BlockNode,
    MarkerPartition current.memory d.n d.markers (children++rest) ∧
    (children.map BlockNode.order).sum=(pre.map BlockNode.order).sum ∧
    current.naturals 8=(children++rest).length
  entry_cap:current.naturals 7≤p.entryCap
  bit_ledger:current.usedBits=2*p.wordWidth*(current.naturals 7)+gridBits
  storage:StorageInvariant current
  controls:SweepControlFrame actualLocalSplitKernel initial current
  native:∀r,current.naturals r≤M

structure SweepPrefixProtected (d:SweepData) (low:ℕ):Prop where
  compact:low≤d.compact
  localBasis:low≤d.localBasis
  workspace:low≤d.workspace
  scratch:low≤d.scratch
  frame:low≤d.frame
  cells:low≤d.cells
  markers:low≤d.markers

structure AllPathsSweepControlFrame (initial current:MachineState actualLevelProgram):Prop where
  status:current.status=.running
  precision:current.precision=initial.precision
  naturals:∀r,FixedSweepNatural r.val → r.val≠23 → current.naturals r=initial.naturals r
  reals:∀r,FixedSweepReal r.val → current.reals r=initial.reals r

theorem AllPathsSweepControlFrame.of_sweep (s t:MachineState actualLevelProgram)
    (h:SweepControlFrame actualLocalSplitKernel s t):AllPathsSweepControlFrame s t:=
  ⟨h.status,h.precision,fun r hr _=>h.naturals r hr,h.reals⟩

theorem AllPathsSweepControlFrame.trans (s t u:MachineState actualLevelProgram)
    (a:AllPathsSweepControlFrame s t) (b:AllPathsSweepControlFrame t u):AllPathsSweepControlFrame s u:=
  ⟨b.status,b.precision.trans a.precision,
    fun r hr h23=>(b.naturals r hr h23).trans (a.naturals r hr h23),
    fun r hr=>(b.reals r hr).trans (a.reals r hr)⟩

structure AllPathsSweepFrame (d:SweepData) (low:ℕ)
    (initial current:MachineState actualLevelProgram):Prop where
  controls:AllPathsSweepControlFrame initial current
  schur:∀a,d.schur≤a → a<d.schur+2*d.n*d.n → current.memory a=initial.memory a
  basis:∀a,d.basis≤a → a<d.basis+2*d.n*d.n → current.memory a=initial.memory a
  snapshot:∀ i,i≤d.n → current.memory (d.snapshot+i)=initial.memory (d.snapshot+i)
  below:∀a,a<low → current.memory a=initial.memory a

theorem AllPathsSweepFrame.refl (d:SweepData) (low:ℕ) (s:MachineState actualLevelProgram)
    (hs:s.status=.running):AllPathsSweepFrame d low s s:=
  ⟨⟨hs,rfl,fun _ _ _=>rfl,fun _ _=>rfl⟩,fun _ _ _=>rfl,fun _ _ _=>rfl,fun _ _=>rfl,fun _ _=>rfl⟩

theorem AllPathsSweepFrame.trans (d:SweepData) (low:ℕ)
    (s t u:MachineState actualLevelProgram) (a:AllPathsSweepFrame d low s t)
    (b:AllPathsSweepFrame d low t u):AllPathsSweepFrame d low s u:=
  ⟨AllPathsSweepControlFrame.trans s t u a.controls b.controls,
    fun addr hlo hhi=>(b.schur addr hlo hhi).trans (a.schur addr hlo hhi),
    fun addr hlo hhi=>(b.basis addr hlo hhi).trans (a.basis addr hlo hhi),
    fun i hi=>(b.snapshot i hi).trans (a.snapshot i hi),
    fun addr haddr=>(b.below addr haddr).trans (a.below addr haddr)⟩

end SchurFormal.BFSLevelVM
