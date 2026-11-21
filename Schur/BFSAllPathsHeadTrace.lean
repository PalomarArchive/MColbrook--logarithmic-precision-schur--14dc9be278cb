module
public import Schur.BFSParentBodyTrace
public import Schur.BFSLevelBoundaryTrace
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

theorem all_paths_head_traced {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (initial s : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (old pre rest : List BlockNode) (node : BlockNode) (gridBits M : ℕ)
    (inv : AllPathsSweepInvariant initial s p d horizontal old gridBits M pre (node::rest))
    (layout : SweepStaticLayout d) (numeric : SweepNumerics p d.n)
    (res : SweepNaturalResources p d M)
    (hTape : 2*p.wordWidth*p.entryCap+gridBits≤cap)
    (literal : NativeLiteralBound actualLevelProgram M) :
    ∃steps,steps≤allPathParentBudget p node.order ∧
      traceAll (levelDescriptorFits (2*p.wordWidth) cap) A tape s steps ∧
      ((AllPathsSweepAbort p (runFrom actualLevelProgram A tape s steps) ∧
        traceSum levelDescriptorCharge A tape s steps≤p.entryCap-s.naturals 7) ∨
       (AllPathsSweepInvariant initial (runFrom actualLevelProgram A tape s steps) p d horizontal old gridBits M
          (pre++[node]) rest ∧
        s.naturals 7≤(runFrom actualLevelProgram A tape s steps).naturals 7 ∧
        traceSum levelDescriptorCharge A tape s steps≤
          (runFrom actualLevelProgram A tape s steps).naturals 7-s.naturals 7)) := by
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
  obtain ⟨T1,hT1,reset1,through1,boundaryCharge,boundaryFit,pc,status,stop,flag,memory,precision,bits,naturals,reals⟩:=
    level_boundary_parent_full_trace A tape first old pre rest node d.n d.snapshot
      inv.old_decomposition inv.snapshot.positive inv.snapshot.order_sum firstPC inv.context.status
      inv.context.order inv.context.snapshot inv.start inv.context.zero inv.context.one inv.context.two
      inv.context.realZero inv.snapshot.markers M (2*p.wordWidth) res.suffix.two inv.native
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
  have bitRoom:middle.usedBits+2*p.wordWidth*(p.entryCap-middle.naturals 7)≤cap:=by
    rw [bits,gUsed,inv.bit_ledger]
    have partitionCap:s.naturals 7+(p.entryCap-s.naturals 7)=p.entryCap:=by have bound:=inv.entry_cap;omega
    calc
      _=2*p.wordWidth*(s.naturals 7+(p.entryCap-s.naturals 7))+gridBits:=by ring
      _=2*p.wordWidth*p.entryCap+gridBits:=by rw [partitionCap]
      _≤cap:=hTape
  obtain ⟨T2,hT2,lastFrame,endNat,lastThrough,outcome,lastFit,normalCharge,abortCharge⟩:=parent_body_all_paths_bounded_traced A tape middle p d horizontal
    children rest node context middlePartition layout numeric
    (runFrom_storageInvariant actualLevelProgram A tape first inv.storage T1) pc
    (gStart.trans (inv.start.trans childrenSum.symm))
    (by rw [gStart,inv.start];exact stop) flag (by rw [gUsed];exact inv.entry_cap)
    bitRoom M res reset1 countBound literal
  let final:MachineState actualLevelProgram:=runFrom actualLevelProgram A tape middle T2
  have execution:runFrom actualLevelProgram A tape s (1+T1+T2)=final:=by
    rw [runFrom_add,runFrom_add,beginRun]
  have frame:=AllPathParentFrame.trans actualLocalSplitKernel s middle final d sourceFrame lastFrame
  have parentOutcome:=AllPathParentOutcome.prepend s middle final p d horizontal children rest node outcome
    gStart gCount gUsed bits
  have update:=all_paths_parent_updates_invariant initial s final p d horizontal old pre rest children node gridBits M
    inv childrenSum count frame parentOutcome endNat
  have firstAvoid:∀i,i<1 → (runFrom actualLevelProgram A tape s i).pc≠4419:=by
    intro i hi
    have zero:i=0:=by omega
    subst i
    change s.pc≠4419
    rw [inv.pc]
    decide
  have firstCharge:=traceSum_zero_of_no_hook 4419 192 196 A tape s 1 firstAvoid
  have firstFit:=traceAll_fits_of_no_hook 4419 192 196 (2*p.wordWidth) A tape s 1 firstAvoid
  change traceSum levelDescriptorCharge A tape s 1=0 at firstCharge
  change traceAll (levelDescriptorFits (2*p.wordWidth) cap) A tape s 1 at firstFit
  have beforeFit:=traceAll_add (levelDescriptorFits (2*p.wordWidth) cap) A tape s 1 T1 firstFit
    (by rw [beginRun];exact boundaryFit)
  have wholeFit:traceAll (levelDescriptorFits (2*p.wordWidth) cap) A tape s (1+T1+T2):=by
    apply traceAll_add _ A tape s (1+T1) T2 beforeFit
    rw [runFrom_add A tape s 1 T1,beginRun]
    exact lastFit
  have chargeEq:traceSum levelDescriptorCharge A tape s (1+T1+T2)=
      traceSum levelDescriptorCharge A tape middle T2:=by
    rw [traceSum_add levelDescriptorCharge A tape s (1+T1) T2,
      traceSum_add levelDescriptorCharge A tape s 1 T1,firstCharge,beginRun,boundaryCharge,zero_add,
      runFrom_add A tape s 1 T1,beginRun,zero_add]
  refine ⟨1+T1+T2,?_,wholeFit,?_⟩
  · unfold allPathParentBudget
    nlinarith
  · rcases update with rejected|complete
    · left
      refine ⟨by rw [execution];exact rejected,?_⟩
      rw [chargeEq,←gUsed]
      exact abortCharge rejected.flag
    · right
      refine ⟨by rw [execution];exact complete,?_,?_⟩
      · rw [execution,←gUsed]
        exact (normalCharge complete.context.flag).1
      · rw [chargeEq,execution,←gUsed]
        exact (normalCharge complete.context.flag).2

#print axioms all_paths_head_traced
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
