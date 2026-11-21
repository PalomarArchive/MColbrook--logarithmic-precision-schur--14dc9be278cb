module
public import Schur.BFSLevelTraceFromHeads
public import Schur.BFSAllPathsHeadTrace
public import Schur.BFSSuffixTraceZero
public section
namespace SchurFormal.BFSLevelVM
open Operational SubdivisionValue BFSPhysical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 65536

theorem all_paths_level_trace_at_return {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState actualLevelProgram) (p:Controls) (d:SweepData) (horizontal:Bool)
    (old:List BlockNode) (gridBits M:ℕ)
    (hpc:s.pc=controlLabel actualLocalSplitKernel 0 (by decide))
    (ctx:SweepContext actualLocalSplitKernel s p d horizontal)
    (partition:MarkerPartition s.memory d.n d.markers old)
    (count:s.naturals 8=old.length) (used:s.naturals 7≤p.entryCap)
    (ledger:s.usedBits=2*p.wordWidth*(s.naturals 7)+gridBits)
    (storage:StorageInvariant s) (native:∀r,s.naturals r≤M)
    (layout:SweepStaticLayout d) (initLayout:SweepInitializationLayout d)
    (suffixLayout:SuffixLayout d.toSuffixData) (numeric:SweepNumerics p d.n)
    (res:SweepNaturalResources p d M)
    (frameRoom:d.frame+2*d.n*d.n≤M) (snapshotRoom:d.snapshot+2*(d.n+1)≤M)
    (literal:NativeControl.Compiler.NativeLiteralBound actualLevelProgram M)
    (room:2*p.wordWidth*p.entryCap+gridBits≤cap)
    (steps:ℕ)
    (returnPC:(runFrom actualLevelProgram A tape s steps).pc=controlLabel actualLocalSplitKernel 1199 (by decide))
    (returnStatus:(runFrom actualLevelProgram A tape s steps).status=.running):
    LevelTraceLedger A tape s p steps:=by
  have noSuffix:∀q:MachineState actualLevelProgram,q.pc=controlLabel actualLocalSplitKernel 1100 (by decide) →
      ∀T,traceSum levelDescriptorCharge A tape q T=0 ∧
        traceAll (levelDescriptorFits (2*p.wordWidth) cap) A tape q T:=by
    intro q qpc T
    apply suffix_trace_zero A tape q _ (2*p.wordWidth) T
    rw [qpc]
    change 480≤(1100:ℕ) ∧1100<1200
    decide
  obtain ⟨first,firstPC,firstStatus,firstTrace⟩:=level_trace_exists_of_heads A tape s p d horizontal old gridBits M
    hpc ctx partition count used ledger storage native layout initLayout suffixLayout numeric res frameRoom snapshotRoom literal
    noSuffix (fun initial pre node rest current invariant=>all_paths_head_traced A tape initial current p d horizontal
      old pre rest node gridBits M invariant layout numeric res room literal)
  exact level_trace_ledger_at_return A tape s p first steps firstPC firstStatus returnPC returnStatus firstTrace

end SchurFormal.BFSLevelVM
