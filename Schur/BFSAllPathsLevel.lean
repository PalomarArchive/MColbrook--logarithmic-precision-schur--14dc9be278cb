module
public import Schur.BFSAllPathsInitialization
public import Schur.BFSAllPathsHead
public import Schur.BFSAllPathsSuffixComposition
public section
namespace SchurFormal.BFSLevelVM
open Operational SubdivisionValue BFSPhysical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

@[expose] def allPathsLevelBudget (p:Controls) (n:ℕ):ℕ:=
  (p.newtonCount+2)*262144*n^3+4096*n^2*(p.wordWidth+p.seriesCount+2)+1024*(n+1)^3

theorem all_paths_level_bounded {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:FairBitTape cap)
    (s:MachineState actualLevelProgram) (p:Controls) (d:SweepData) (horizontal:Bool)
    (old:List BlockNode) (gridBits M:ℕ)
    (hpc:s.pc=controlLabel actualLocalSplitKernel 0 (by decide))
    (ctx:SweepContext actualLocalSplitKernel s p d horizontal)
    (partition:MarkerPartition s.memory d.n d.markers old)
    (count:s.naturals 8=old.length) (used:s.naturals 7≤p.entryCap)
    (ledger:s.usedBits=2*p.wordWidth*(s.naturals 7)+gridBits)
    (storage:StorageInvariant s) (native:∀r,s.naturals r≤M)
    (layout:SweepStaticLayout d) (initLayout:SweepInitializationLayout d)
    (suffixLayout:SuffixLayout d.toSuffixData)
    (markerOutside:∀i,i≤d.n → SuffixOutside d.toSuffixData (d.markers+i))
    (numeric:SweepNumerics p d.n) (res:SweepNaturalResources p d M)
    (frameRoom:d.frame+2*d.n*d.n≤M) (snapshotRoom:d.snapshot+2*(d.n+1)≤M)
    (room:2*p.wordWidth*p.entryCap+gridBits≤cap)
    (literal:NativeControl.Compiler.NativeLiteralBound actualLevelProgram M):
    ∃steps≤allPathsLevelBudget p d.n,
      AllPathsLevelReturn s (runFrom actualLevelProgram A tape s steps) p d horizontal gridBits ∧
      (∀r,(runFrom actualLevelProgram A tape s steps).naturals r≤M) ∧
      ∀t,t≤steps → ∀r,(runFrom actualLevelProgram A tape s t).naturals r≤M^(2^128):=by
  let TI:=8*d.n*d.n+24*d.n+63
  let u:=runFrom actualLevelProgram A tape s TI
  obtain ⟨inv,counters,below,initialThrough⟩:=all_paths_level_initialization A tape s p d horizontal old gridBits M
    hpc ctx partition count used ledger storage native layout initLayout res.suffix.two frameRoom snapshotRoom literal
  obtain ⟨T,hT,frame,endNat,through,outcome⟩:=all_paths_sweep_with_parent A tape u p d horizontal old gridBits M
    (by have two:=res.suffix.two;omega)
    (fun pre node rest current invariant=>all_paths_head A tape u current p d horizontal old pre rest node gridBits M
      invariant layout numeric res room literal) inv
  obtain ⟨tail,hTail,returned,reset,tailThrough⟩:=all_paths_level_body_of_sweep A tape u p d horizontal old gridBits M T
    res.suffix.two numeric.precision suffixLayout res markerOutside literal inv.storage inv.context frame endNat through outcome
  let out:=runFrom actualLevelProgram A tape u tail
  have combined:AllPathsLevelReturn s out p d horizontal gridBits:=by
    refine ⟨returned.pc,returned.status,returned.precision,returned.flag,
      CounterFrame_trans actualLocalSplitKernel s u out counters returned.counters,returned.storage,?_,returned.normal,
      returned.zero,returned.one,returned.two⟩
    intro a ha
    exact (returned.below a ha).trans (below a ha)
  have execution:runFrom actualLevelProgram A tape s (TI+tail)=out:=by rw [runFrom_add]
  have allThrough:=prefix_naturals_append A tape s u TI tail (M^(2^128)) rfl initialThrough tailThrough
  refine ⟨TI+tail,?_,?_,?_,allThrough⟩
  · dsimp only [TI,allPathsLevelBudget]
    have small:8*d.n*d.n+24*d.n+64+512*(d.n+1)^3≤1024*(d.n+1)^3:=by nlinarith [Nat.zero_le (d.n^3)]
    omega
  · rw [execution];exact combined
  · rw [execution];exact reset

end SchurFormal.BFSLevelVM
