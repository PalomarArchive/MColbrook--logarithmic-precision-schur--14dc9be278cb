module
public import Schur.BFSLevelInitializationMemory
public import Schur.BFSLevelInitializationBounds
public import Schur.BFSAllPathsLevelReturn
public section
namespace SchurFormal.BFSLevelVM
open Operational SubdivisionValue BFSPhysical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
local instance : NeZero actualLevelProgram.realRegisters:=⟨by change (224:ℕ)≠0;decide⟩

theorem all_paths_level_initialization {inputOrder cap : ℕ}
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
    (hM:2≤M) (frameRoom:d.frame+2*d.n*d.n≤M)
    (snapshotRoom:d.snapshot+2*(d.n+1)≤M)
    (literal:NativeControl.Compiler.NativeLiteralBound actualLevelProgram M) :
    let out:=runFrom actualLevelProgram A tape s (8*d.n*d.n+24*d.n+63)
    AllPathsSweepInvariant out out p d horizontal old gridBits M [] old ∧
    CounterFrame actualLocalSplitKernel s out ∧
    (∀a,ProtectedLevelPrefix d a → out.memory a=s.memory a) ∧
    ∀t,t≤8*d.n*d.n+24*d.n+63 → ∀r,
      (runFrom actualLevelProgram A tape s t).naturals r≤M^(2^128):=by
  let out:=runFrom actualLevelProgram A tape s (8*d.n*d.n+24*d.n+63)
  obtain ⟨context,start,entries,blocks,level,depth,stored⟩:=
    level_initialized_context actualLocalSplitKernel A tape s p d horizontal hpc ctx storage
  have returned:=level_initialized_return actualLocalSplitKernel A tape s d.n hpc ctx.status ctx.order
  have memory:=level_initialized_memory A tape s d hpc ctx.status ctx.order ctx.frame ctx.markers ctx.snapshot initLayout
  have caps:=level_initialization_natural_bounds actualLocalSplitKernel A tape s d.n M hpc ctx.status ctx.order
    hM native (by rw [ctx.frame];exact frameRoom) (by rw [ctx.snapshot];exact snapshotRoom) literal
  change out.naturals 3=0 at start
  change out.naturals 7=s.naturals 7 at entries
  change out.naturals 8=s.naturals 8 at blocks
  let m₀:=Function.update s.memory (s.naturals 26) (s.reals 8)
  have before(i:SweepBuffer)(a:ℕ)(ha:InSweepBuffer d.buffers d.n i a):m₀ a=s.memory a:=by
    have different:=layout.kernel.scratch i a ha
    rw [←ctx.scratch] at different
    exact Function.update_of_ne different _ _
  have markers:MarkerPartition out.memory d.n d.markers old:=by
    apply MarkerPartition.memory_frame s.memory out.memory d.n d.markers old partition
    intro i hi
    rw [memory]
    exact (initialized_memory_live d m₀ (s.reals 8) initLayout .markers (by decide) (by decide)
      (d.markers+i) (by change d.markers≤d.markers+i ∧ d.markers+i<d.markers+(d.n+1);omega)).trans
      (before .markers _ (by change d.markers≤d.markers+i ∧ d.markers+i<d.markers+(d.n+1);omega))
  have snapshot:MarkerPartition out.memory d.n d.snapshot old:=by
    refine ⟨partition.positive,partition.order_sum,?_⟩
    intro i hi
    rw [memory,initialized_memory_snapshot d m₀ (s.reals 8) initLayout i hi,
      before .markers (d.markers+i) (by change d.markers≤d.markers+i ∧ d.markers+i<d.markers+(d.n+1);omega)]
    exact partition.markers i hi
  have inv:AllPathsSweepInvariant out out p d horizontal old gridBits M [] old:=by
    refine ⟨context,returned.1,by simp,snapshot,?_,?_,?_,?_,stored,
      ⟨context.status,rfl,fun _ _=>rfl,fun _ _=>rfl⟩,caps.1⟩
    · simpa only [List.map_nil,List.sum_nil] using start
    · refine ⟨[],?_,by simp,?_⟩
      · simpa only [List.nil_append] using markers
      · simpa only [List.nil_append] using blocks.trans count
    · exact entries.trans_le used
    · exact returned.2.2.2.1.trans (ledger.trans (by rw [entries]))
  refine ⟨inv,⟨level,depth⟩,?_,caps.2⟩
  intro a ha
  rw [memory]
  rcases ha with ⟨protect,snap,_⟩
  rcases protect with ⟨frame,_,_,_,_,_,scratch⟩
  simp only [initializedSweepMemory]
  rw [if_neg (by omega),if_neg (by omega)]
  exact Function.update_of_ne (by rw [ctx.scratch];omega) _ _

end SchurFormal.BFSLevelVM
