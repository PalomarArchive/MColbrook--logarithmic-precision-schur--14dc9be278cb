module
public import Schur.BFSParentBodyAllPaths
public import Schur.BFSLevelBoundaryBounded
public import Schur.BFSAllPathsParentInvariant
public section
namespace SchurFormal.BFSLevelVM
open Operational SubdivisionValue BFSPhysical NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters
local instance : NeZero actualLevelProgram.realRegisters:=⟨by change (224:ℕ)≠0;decide⟩

theorem all_paths_head {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (initial s : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (old pre rest : List BlockNode) (node : BlockNode) (gridBits M : ℕ)
    (inv : AllPathsSweepInvariant initial s p d horizontal old gridBits M pre (node::rest))
    (layout : SweepStaticLayout d) (numeric : SweepNumerics p d.n)
    (res : SweepNaturalResources p d M)
    (hTape : 2*p.wordWidth*p.entryCap+gridBits≤cap)
    (literal : NativeLiteralBound actualLevelProgram M) :
    ∃steps,steps≤allPathParentBudget p node.order ∧
      AllPathParentFrame actualLocalSplitKernel s (runFrom actualLevelProgram A tape s steps) d ∧
      (∀r,(runFrom actualLevelProgram A tape s steps).naturals r≤M) ∧
      (∀u,u≤steps→∀r,(runFrom actualLevelProgram A tape s u).naturals r≤M^(2^128)) ∧
      (AllPathsSweepAbort p (runFrom actualLevelProgram A tape s steps) ∨
       AllPathsSweepInvariant initial (runFrom actualLevelProgram A tape s steps) p d horizontal old gridBits M
         (pre++[node]) rest) := by
  obtain ⟨children,partition,childrenSum,count⟩:=inv.refined
  have oldPartition:MarkerPartition s.memory d.n d.snapshot (pre++node::rest):=by
    simpa only [inv.old_decomposition] using inv.snapshot
  obtain ⟨positive,parentBound⟩:=MarkerPartition.parent_bound s.memory d.n d.snapshot pre rest node oldPartition
  have startLess:s.naturals 3<s.naturals 0:=by rw [inv.start,inv.context.order];omega
  let first:MachineState actualLevelProgram:=loopTestAfter actualLocalSplitKernel s
  have beginRun:=loop_test_steps actualLocalSplitKernel A tape s inv.pc inv.context.status
  change runFrom actualLevelProgram A tape s 1=first at beginRun
  have firstPC:first.pc=controlLabel actualLocalSplitKernel 13 (by decide):=by
    simp only [first,loopTestAfter,if_pos startLess]
  obtain ⟨T1,hT1,reset1,through1,pc,status,stop,flag,memory,precision,bits,naturals,reals⟩:=
    level_boundary_parent_full_bounded actualLocalSplitKernel A tape first old pre rest node d.n d.snapshot
      inv.old_decomposition inv.snapshot.positive inv.snapshot.order_sum firstPC inv.context.status
      inv.context.order inv.context.snapshot inv.start inv.context.zero inv.context.one inv.context.two
      inv.context.realZero inv.snapshot.markers M res.suffix.two inv.native
      (by have room:=res.snapshot;omega) (by have room:=res.snapshot;omega) literal
  let middle:MachineState actualLevelProgram:=runFrom actualLevelProgram A tape first T1
  change middle.pc=controlLabel actualLocalSplitKernel 16 (by decide) at pc
  change middle.status=.running at status
  change middle.naturals 40=(pre.map BlockNode.order).sum+node.order at stop
  change middle.naturals 42=0 at flag
  change middle.memory=s.memory at memory
  change middle.precision=s.precision at precision
  change middle.usedBits=s.usedBits at bits
  change ∀r : Fin (actualLevelProgram.extraNaturals+3),r.val<32 ∨43≤r.val→
    middle.naturals r=s.naturals r at naturals
  change ∀r : Fin actualLevelProgram.realRegisters,r≠16→middle.reals r=s.reals r at reals
  change ∀r,middle.naturals r≤M at reset1
  have control:SweepControlFrame actualLocalSplitKernel s middle:=by
    refine ⟨status,precision,?_,?_⟩
    · intro r hr
      apply naturals r
      dsimp only [FixedSweepNatural] at hr
      omega
    · intro r hr
      apply reals r
      intro equal
      have value:=congrArg Fin.val equal
      change r.val=16 at value
      dsimp only [FixedSweepReal] at hr
      omega
  have context:=SweepContext.control_frame actualLocalSplitKernel s middle p d horizontal inv.context control
  have gStart:middle.naturals 3=s.naturals 3:=naturals 3 (Or.inl (by change 3<32;decide))
  have gUsed:middle.naturals 7=s.naturals 7:=naturals 7 (Or.inl (by change 7<32;decide))
  have gCount:middle.naturals 8=s.naturals 8:=naturals 8 (Or.inl (by change 8<32;decide))
  have sourceFrame:AllPathParentFrame actualLocalSplitKernel s middle d:=
    ⟨precision,fun r hr _=>control.naturals r hr,control.reals,
      fun _ _ _ _ a _=>congrFun memory a,fun a _=>congrFun memory a⟩
  have middlePartition:MarkerPartition middle.memory d.n d.markers (children++node::rest):=by
    rw [memory];exact partition
  have countBound:middle.naturals 8≤d.n:=by
    rw [gCount,count]
    exact MarkerPartition.length_le s.memory d.n d.markers (children++node::rest) partition
  have fit:∀r,r≤node.order→middle.naturals 7+node.order*r≤p.entryCap→
      middle.usedBits+2*p.wordWidth*(node.order*r)≤cap:=by
    intro r _ hfit
    rw [gUsed] at hfit
    calc
      middle.usedBits+2*p.wordWidth*(node.order*r)=
          2*p.wordWidth*(s.naturals 7+node.order*r)+gridBits:=by rw [bits,inv.bit_ledger];ring
      _≤2*p.wordWidth*p.entryCap+gridBits:=Nat.add_le_add_right (Nat.mul_le_mul_left _ hfit) _
      _≤cap:=hTape
  obtain ⟨T2,hT2,lastFrame,endNat,lastThrough,outcome⟩:=parent_body_all_paths_bounded A tape middle p d horizontal
    children rest node context middlePartition layout numeric
    (runFrom_storageInvariant actualLevelProgram A tape first inv.storage T1) pc
    (gStart.trans (inv.start.trans childrenSum.symm))
    (by rw [gStart,inv.start];exact stop) flag (by rw [gUsed];exact inv.entry_cap)
    fit M res reset1 countBound literal
  let final:MachineState actualLevelProgram:=runFrom actualLevelProgram A tape middle T2
  have execution:runFrom actualLevelProgram A tape s (1+T1+T2)=final:=by
    rw [runFrom_add,runFrom_add,beginRun]
  have frame:=AllPathParentFrame.trans actualLocalSplitKernel s middle final d sourceFrame lastFrame
  have parentOutcome:=AllPathParentOutcome.prepend s middle final p d horizontal children rest node outcome
    gStart gCount gUsed bits
  have update:=all_paths_parent_updates_invariant initial s final p d horizontal old pre rest children node gridBits M
    inv childrenSum count frame parentOutcome endNat
  have beforeThrough:∀u,u≤1→∀r,(runFrom actualLevelProgram A tape s u).naturals r≤M^(2^128):=by
    intro u hu r
    exact runFrom_prefix_naturals_bound A tape s M 128 res.suffix.two literal inv.native u (by omega) r
  have combined:=prefix_naturals_append A tape first middle T1 T2 (M^(2^128)) rfl
    (fun u hu r=>(through1 u hu r).trans (Nat.pow_le_pow_right (by have four:=SweepNaturalResources.four p d M res;omega) (by decide))) lastThrough
  have allThrough:=prefix_naturals_append A tape s first 1 (T1+T2) (M^(2^128)) beginRun beforeThrough combined
  refine ⟨1+T1+T2,?_,?_,?_,?_,?_⟩
  · unfold allPathParentBudget
    nlinarith
  · rw [execution];exact frame
  · rw [execution];exact endNat
  · simpa only [Nat.add_assoc] using allThrough
  · rw [execution];exact update

#print axioms all_paths_head
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
