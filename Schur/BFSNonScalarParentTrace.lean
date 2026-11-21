module
public import Schur.BFSParentOutcomePrepend
public import Schur.BFSLoadedParentTrace
public import Schur.BFSNonScalarExtractionTrace
public import Schur.BFSNonScalarExtractionNaturalBounds
public import Schur.BFSLevelExtractedValue
public section
namespace SchurFormal.BFSLevelVM
open Operational SubdivisionValue BFSPhysical NativeControl.Compiler MultiplyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem nonscalar_parent_all_paths_bounded_traced {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (pre rest : List BlockNode) (node : BlockNode)
    (ctx : SweepContext actualLocalSplitKernel s p d horizontal)
    (partition : MarkerPartition s.memory d.n d.markers (pre++node::rest))
    (layout : SweepStaticLayout d) (numeric : SweepNumerics p d.n) (storage : StorageInvariant s)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 16 (by decide))
    (hStart : s.naturals 3=(pre.map BlockNode.order).sum)
    (hStop : s.naturals 40=s.naturals 3+node.order) (hFlag : s.naturals 42=0)
    (hnonscalar : node.order≠1) (hused : s.naturals 7≤p.entryCap)
    (bitRoom : s.usedBits+2*p.wordWidth*(p.entryCap-s.naturals 7)≤cap)
    (M : ℕ) (res : SweepNaturalResources p d M) (hNat : ∀r,s.naturals r≤M)
    (hCount : s.naturals 8≤d.n) (literal : NativeLiteralBound actualLevelProgram M) :
    ∃steps,steps≤(p.newtonCount+2)*32768*(node.order+1)^3+
      1024*(node.order+1)^2*(p.wordWidth+p.seriesCount+1)+512*(node.order+1)^2 ∧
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
  obtain ⟨positive,parentBound⟩:=MarkerPartition.parent_bound s.memory d.n d.markers pre rest node partition
  have bound:s.naturals 3+node.order≤d.n:=by rw [hStart];exact parentBound
  have hmn:node.order≤d.n:=by omega
  have square:=Nat.mul_le_mul hmn hmn
  let T1:=(20*node.order+4)*node.order+22
  let middle:=runFrom actualLevelProgram A tape s T1
  obtain ⟨pc,status,precision,bits,start,stop,order,_,naturals,reals,counters,outside⟩:=
    nonscalar_extracted_value actualLocalSplitKernel A tape s node.order (s.naturals 3)
      (memoryMatrix d.n (s.naturals 9) s.memory) bound hpc ctx.status ctx.order rfl hStop
      hnonscalar hFlag ctx.zero ctx.one ctx.two rfl
      (by simpa only [ctx.schur,ctx.compact] using layout.extract_separated d node.order (s.naturals 3) bound)
  change middle.pc=controlLabel actualLocalSplitKernel 41 (by decide) at pc
  change middle.status=.running at status
  change middle.precision=s.precision at precision
  change middle.usedBits=s.usedBits at bits
  change middle.naturals 3=s.naturals 3 at start
  change middle.naturals 4=s.naturals 3+node.order at stop
  change middle.naturals 5=node.order at order
  change ∀a,a<s.naturals 14 ∨s.naturals 14+2*node.order*node.order≤a→middle.memory a=s.memory a at outside
  have bounded:=nonscalar_extraction_natural_bounds actualLocalSplitKernel A tape s node.order (s.naturals 3) M
    hpc ctx.status rfl hStop hnonscalar hFlag ctx.zero ctx.one ctx.two
    res.suffix.two hNat (by rw [ctx.compact];have room:=res.compact;nlinarith) literal
  have control:SweepControlFrame actualLocalSplitKernel s middle:=by
    refine ⟨status,precision,?_,?_⟩
    · intro r hr
      apply naturals r (by dsimp only [FixedSweepNatural] at hr;omega)
      all_goals intro heq;have hv:=congrArg Fin.val heq
      · change r.val=4 at hv;dsimp only [FixedSweepNatural] at hr;omega
      · change r.val=5 at hv;dsimp only [FixedSweepNatural] at hr;omega
      · change r.val=24 at hv;dsimp only [FixedSweepNatural] at hr;omega
    · intro r hr
      exact reals r (Or.inl (by dsimp only [FixedSweepReal] at hr;omega))
  have context:=SweepContext.control_frame actualLocalSplitKernel s middle p d horizontal ctx control
  have memory:∀a,a<d.compact ∨d.compact+2*node.order*node.order≤a→middle.memory a=s.memory a:=by
    simpa only [ctx.compact] using outside
  have live:=SweepKernelLayout.compact_protected s.memory middle.memory d.buffers d.compact d.localBasis
    d.workspace d.scratch layout.kernel hmn memory
  have middlePartition:=marker_partition_of_live_memory s.memory middle.memory d.buffers (pre++node::rest) partition live
  have stable (r : Fin (actualLevelProgram.extraNaturals+3)) (hr:r.val<32)
      (h4:r≠4) (h5:r≠5) (h24:r≠24) :middle.naturals r=s.naturals r:=naturals r (Or.inl hr) h4 h5 h24
  have used:middle.naturals 7=s.naturals 7:=stable 7 (by change 7<32;decide)
    (by intro e;have v:=congrArg Fin.val e;change (7:ℕ)=4 at v;omega)
    (by intro e;have v:=congrArg Fin.val e;change (7:ℕ)=5 at v;omega)
    (by intro e;have v:=congrArg Fin.val e;change (7:ℕ)=24 at v;omega)
  have count:middle.naturals 8=s.naturals 8:=stable 8 (by change 8<32;decide)
    (by intro e;have v:=congrArg Fin.val e;change (8:ℕ)=4 at v;omega)
    (by intro e;have v:=congrArg Fin.val e;change (8:ℕ)=5 at v;omega)
    (by intro e;have v:=congrArg Fin.val e;change (8:ℕ)=24 at v;omega)
  have sourceFrame:AllPathParentFrame actualLocalSplitKernel s middle d:=
    ⟨precision,fun r hr _=>control.naturals r hr,control.reals,
      fun i _ _ _ a ha=>live i a ha,fun a ha=>memory a (Or.inl ha.2.2.2.1)⟩
  obtain ⟨T2,hT2,frame,endNat,through,outcome,fits,normalTrace,abortTrace⟩:=loaded_parent_all_paths_bounded_traced A tape middle p d horizontal pre rest node
    context middlePartition layout numeric (runFrom_storageInvariant actualLevelProgram A tape s storage T1)
    pc (start.trans hStart) (by rw [start];exact stop) order (by rw [used];exact hused)
    (by simpa only [used,bits] using bitRoom) M res bounded.1 (by rw [count];exact hCount) literal
  let final:=runFrom actualLevelProgram A tape middle T2
  have execution:runFrom actualLevelProgram A tape s (T1+T2)=final:=runFrom_add A tape s T1 T2
  obtain ⟨beforeCharge,beforeFits⟩:=nonscalar_extraction_trace_zero A tape s node.order (2*p.wordWidth)
    hpc ctx.status hStop hnonscalar hFlag ctx.zero ctx.one ctx.two
  have fullFits:=traceAll_add (levelDescriptorFits (2*p.wordWidth) cap) A tape s T1 T2 beforeFits fits
  have fullCharge:traceSum levelDescriptorCharge A tape s (T1+T2)=traceSum levelDescriptorCharge A tape middle T2:=by
    rw [traceSum_add,beforeCharge,Nat.zero_add]
  refine ⟨T1+T2,?_,?_,?_,?_,?_,fullFits,?_,?_⟩
  · dsimp only [T1]
    nlinarith
  · rw [execution];exact AllPathParentFrame.trans actualLocalSplitKernel s middle final d sourceFrame frame
  · rw [execution];exact endNat
  · exact prefix_naturals_append A tape s middle T1 T2 (M^(2^128)) rfl
      (fun u hu r=>(bounded.2 u hu r).trans (Nat.pow_le_pow_right (by have four:=SweepNaturalResources.four p d M res;omega) (by decide))) through
  · rw [execution]
    exact AllPathParentOutcome.prepend s middle final p d horizontal pre rest node outcome start count used bits

  · intro flag
    have h:=normalTrace (by simpa only [execution] using flag)
    rw [used] at h
    simpa only [execution,fullCharge] using h
  · intro flag
    have h:=abortTrace (by simpa only [execution] using flag)
    rw [used] at h
    rw [fullCharge]
    exact h

#print axioms nonscalar_parent_all_paths_bounded_traced
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
