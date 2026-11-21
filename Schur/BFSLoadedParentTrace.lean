module
public import Schur.BFSLoadedParentAllPaths
public import Schur.BFSLoadedNumericalTrace
public import Schur.BFSNumericalContinuationTrace
public import Schur.BFSNumericalMarkerNormal
public import Schur.BFSNumericalSweepNaturalBounds
public import Schur.BFSAllPathParentFrame
public import Schur.BFSParentCosts
public section
namespace SchurFormal.BFSLevelVM
open Operational SubdivisionValue BFSPhysical NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem loaded_parent_all_paths_bounded_traced {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (pre rest : List BlockNode) (node : BlockNode)
    (ctx : SweepContext actualLocalSplitKernel s p d horizontal)
    (partition : MarkerPartition s.memory d.n d.markers (pre++node::rest))
    (layout : SweepStaticLayout d) (numeric : SweepNumerics p d.n) (storage : StorageInvariant s)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 41 (by decide))
    (hStart : s.naturals 3=(pre.map BlockNode.order).sum)
    (hStop : s.naturals 4=s.naturals 3+node.order) (hOrder : s.naturals 5=node.order)
    (hused : s.naturals 7≤p.entryCap)
    (bitRoom : s.usedBits+2*p.wordWidth*(p.entryCap-s.naturals 7)≤cap)
    (M : ℕ) (res : SweepNaturalResources p d M) (hNat : ∀r,s.naturals r≤M)
    (hCount : s.naturals 8≤d.n) (literal : NativeLiteralBound actualLevelProgram M) :
    ∃steps,steps≤(p.newtonCount+2)*32768*(node.order+1)^3+
      1024*(node.order+1)^2*(p.wordWidth+p.seriesCount+1)+200*(node.order+1)^2+39 ∧
      AllPathParentFrame actualLocalSplitKernel s (runFrom actualLevelProgram A tape s steps) d ∧
      (∀r,(runFrom actualLevelProgram A tape s steps).naturals r≤M) ∧
      (∀u,u≤steps→∀r,(runFrom actualLevelProgram A tape s u).naturals r≤M^(2^128)) ∧
      AllPathParentOutcome s (runFrom actualLevelProgram A tape s steps) p d horizontal pre rest node ∧
      traceAll (levelDescriptorFits (2*p.wordWidth) cap) A tape s steps ∧
      ((runFrom actualLevelProgram A tape s steps).naturals 23=0→
        s.naturals 7≤(runFrom actualLevelProgram A tape s steps).naturals 7 ∧
        traceSum levelDescriptorCharge A tape s steps≤(runFrom actualLevelProgram A tape s steps).naturals 7-s.naturals 7) ∧
      ((runFrom actualLevelProgram A tape s steps).naturals 23=1→
        traceSum levelDescriptorCharge A tape s steps≤p.entryCap-s.naturals 7) := by
  obtain ⟨positive,bound⟩:=MarkerPartition.parent_bound s.memory d.n d.markers pre rest node partition
  have hbound:s.naturals 3+s.naturals 5≤d.n:=by rw [hStart,hOrder];exact bound
  obtain ⟨T,hT,num,reset,through,numFits,numCharge⟩:=loaded_numerical_all_paths_bounded_traced A tape s p d horizontal
    ctx layout numeric storage hpc (by rw [hOrder];exact positive) hbound hused
    bitRoom M res hNat literal
  let middle:=runFrom actualLevelProgram A tape s T
  let U:=numericalContinuationSteps node.order (middle.naturals 196) (middle.naturals 197) (middle.naturals 198)
  let final:=runFrom actualLevelProgram A tape middle U
  have markers:MarkerPartition middle.memory d.n d.markers (pre++node::rest):=
    marker_partition_of_live_memory s.memory middle.memory d.buffers (pre++node::rest) partition num.live
  have start:middle.naturals 3=(pre.map BlockNode.order).sum:=num.start.trans hStart
  have stop:middle.naturals 4=middle.naturals 3+node.order:=by rw [num.stop,num.start];exact hStop
  have order:middle.naturals 5=node.order:=num.order.trans hOrder
  have tail:NumericalMarkerReturn actualLocalSplitKernel middle final d horizontal pre rest node:=
    numerical_marker_total actualLocalSplitKernel A tape middle p d horizontal pre rest node
    num.context layout markers num.pc start stop order
  have bounded:=numerical_sweep_continuation_natural_bounds actualLocalSplitKernel A tape middle p d horizontal
    num.context num.pc M res (by rw [num.start,num.order];exact hbound)
    (by rw [num.count];exact hCount) reset literal
  rw [order] at bounded
  have execution:runFrom actualLevelProgram A tape s (T+U)=final:=runFrom_add A tape s T U
  have throughAll:=prefix_naturals_append A tape s middle T U (M^(2^128)) rfl
    (fun u hu r=>(through u hu r).trans (Nat.pow_le_pow_right
      (by have four:=SweepNaturalResources.four p d M res;omega) (by decide))) bounded.2
  have frame:AllPathParentFrame actualLocalSplitKernel s final d:=by
    refine ⟨tail.precision.trans num.control.precision,?_,?_,?_,?_⟩
    · intro r hr h23
      exact (tail.naturals r hr h23).trans (num.control.naturals r hr)
    · intro r hr
      exact (tail.reals r hr).trans (num.control.reals r hr)
    · intro i hi hc hm a ha
      exact (tail.memory_live i hi hc hm a ha).trans (num.live i a ha)
    · intro a ha
      exact (tail.memory_prefix a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.2.1).trans
        (num.protectedPrefix a ha.2.2.2.2.1 ha.2.2.2.2.2.1 (Nat.ne_of_lt ha.2.2.2.2.2.2))
  have result:AllPathParentOutcome s final p d horizontal pre rest node:=by
    refine ⟨tail.status,runFrom_storageInvariant actualLevelProgram A tape middle num.storage U,?_⟩
    rcases tail.outcome with rejected | normal
    · exact Or.inl ⟨rejected.1,rejected.2.1⟩
    · obtain ⟨rank,rankEq,pc,advance,count,entries,flag,refined⟩:=normal
      have accepted:middle.naturals 198=0:=
        numerical_normal_source_flag actualLocalSplitKernel A tape middle node.order
          num.pc num.context.status num.context.zero pc
      have entriesFinal:final.naturals 7=middle.naturals 199:=entries
      have bitsFinal:final.usedBits=middle.usedBits:=tail.bits
      have sourceEntries:middle.naturals 199=
          (if middle.naturals 196=0 ∨middle.naturals 196=s.naturals 5 then s.naturals 7
          else s.naturals 7+s.naturals 5*middle.naturals 196):=num.normalEntries accepted
      have normalFrame:SweepControlFrame actualLocalSplitKernel middle final:=
        ⟨tail.status,tail.precision,fun r hr=>by
          by_cases h23:r=23
          · subst r;exact flag
          · exact tail.naturals r hr h23,tail.reals⟩
      have context:=SweepContext.control_frame actualLocalSplitKernel middle final p d horizontal num.context normalFrame
      right
      refine ⟨rank,pc,advance.trans (num.stop.trans hStop),?_,?_,?_,?_,context,refined⟩
      · rw [num.count] at count;exact count
      · rw [entriesFinal,sourceEntries,←rankEq,hOrder]
      · rw [entriesFinal];exact num.entries
      · rw [entriesFinal,bitsFinal];exact num.normalBits accepted
  obtain ⟨tailCharge,tailFits⟩:=numerical_continuation_trace_zero A tape middle p.b (2*p.wordWidth) horizontal
    num.pc num.context.status num.context.horizontal num.context.zero num.context.one num.context.two
  rw [order] at tailCharge tailFits
  have fullFits:=traceAll_add (levelDescriptorFits (2*p.wordWidth) cap) A tape s T U numFits tailFits
  have fullCharge:traceSum levelDescriptorCharge A tape s (T+U)=traceSum levelDescriptorCharge A tape s T:=by
    rw [traceSum_add,tailCharge,Nat.add_zero]
  have ledgerCharge:traceSum levelDescriptorCharge A tape s T≤
      if middle.naturals 198=0 then middle.naturals 199-s.naturals 7 else p.entryCap-s.naturals 7:=numCharge
  have normalCharge:final.naturals 23=0→s.naturals 7≤final.naturals 7 ∧
      traceSum levelDescriptorCharge A tape s (T+U)≤final.naturals 7-s.naturals 7:=by
    intro flag
    rcases tail.outcome with rejected|normal
    · omega
    · obtain ⟨rank,rankEq,pc,advance,count,entries,keepFlag,refined⟩:=normal
      have accepted:middle.naturals 198=0:=numerical_normal_source_flag actualLocalSplitKernel A tape middle node.order
        num.pc num.context.status num.context.zero pc
      rw [accepted,if_pos rfl] at ledgerCharge
      exact ⟨num.entries.1.trans_eq entries.symm,by rw [fullCharge,entries];exact ledgerCharge⟩
  have abortCharge:traceSum levelDescriptorCharge A tape s (T+U)≤p.entryCap-s.naturals 7:=by
    rw [fullCharge]
    by_cases accepted:middle.naturals 198=0
    · rw [if_pos accepted] at ledgerCharge
      exact ledgerCharge.trans (Nat.sub_le_sub_right num.entries.2 _)
    · simpa only [if_neg accepted] using ledgerCharge
  refine ⟨T+U,?_,?_,?_,?_,?_,fullFits,?_,?_⟩
  · have tailCost:=numerical_continuation_steps_le node.order (middle.naturals 196) (middle.naturals 197) (middle.naturals 198)
    rw [hOrder] at hT
    change T≤_ at hT
    change U≤200*(node.order+1)^2 at tailCost
    nlinarith
  · rw [execution];exact frame
  · rw [execution];exact bounded.1
  · exact throughAll
  · rw [execution];exact result

  · rw [execution];exact normalCharge
  · intro _;exact abortCharge

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
