module
public import Schur.BFSAllPathsLevelReturn
public import Schur.BFSSweepNaturalResources
public import Schur.MachineNaturalBounds
public section
namespace SchurFormal.BFSLevelVM
open Operational SubdivisionValue BFSPhysical NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option maxRecDepth 65536

theorem all_paths_level_body_of_sweep {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:FairBitTape cap)
    (s:MachineState actualLevelProgram) (p:Controls) (d:SweepData) (horizontal:Bool)
    (old:List BlockNode) (gridBits M T:ℕ) (hM:2≤M) (hb:2≤p.b)
    (layout:SuffixLayout d.toSuffixData) (res:SweepNaturalResources p d M)
    (markerOutside:∀ i,i≤d.n → SuffixOutside d.toSuffixData (d.markers+i))
    (literal:NativeLiteralBound actualLevelProgram M) (storage:StorageInvariant s)
    (context:SweepContext actualLocalSplitKernel s p d horizontal)
    (frame:AllPathParentFrame actualLocalSplitKernel s (runFrom actualLevelProgram A tape s T) d)
    (native:∀r,(runFrom actualLevelProgram A tape s T).naturals r≤M)
    (through:∀t,t≤T → ∀r,(runFrom actualLevelProgram A tape s t).naturals r≤M^(2^128))
    (sweep:AllPathsSweepAbort p (runFrom actualLevelProgram A tape s T) ∨
      AllPathsSweepInvariant s (runFrom actualLevelProgram A tape s T)
        p d horizontal old gridBits M old []):
    ∃steps≤T+512*(d.n+1)^3+1,
      AllPathsLevelReturn s (runFrom actualLevelProgram A tape s steps) p d horizontal gridBits ∧
      (∀r,(runFrom actualLevelProgram A tape s steps).naturals r≤M) ∧
      ∀t,t≤steps → ∀r,(runFrom actualLevelProgram A tape s t).naturals r≤M^(2^128):=by
  let u:=runFrom actualLevelProgram A tape s T
  have counters:CounterFrame actualLocalSplitKernel s u:=
    ⟨frame.naturals 58 (by norm_num [FixedSweepNatural]) (by decide),
      frame.naturals 59 (by norm_num [FixedSweepNatural]) (by decide)⟩
  rcases sweep with aborted|complete
  · have ret:AllPathsLevelReturn s u p d horizontal gridBits:=by
      refine ⟨aborted.pc,aborted.status,aborted.precision,Or.inr aborted.flag,counters,
        runFrom_storageInvariant actualLevelProgram A tape s storage T,?_,?_,?_,?_,?_⟩
      · intro a ha
        exact frame.memory_prefix a ha.1
      · intro normal
        rw [aborted.flag] at normal
        cases normal
      · exact (frame.naturals 30 (by norm_num [FixedSweepNatural]) (by decide)).trans context.zero
      · exact (frame.naturals 31 (by norm_num [FixedSweepNatural]) (by decide)).trans context.one
      · exact (frame.naturals 29 (by norm_num [FixedSweepNatural]) (by decide)).trans context.two
    exact ⟨T,by omega,ret,native,through⟩
  have endPosition:u.naturals 3=d.n:=complete.start.trans complete.snapshot.order_sum
  have notLess:¬u.naturals 3<u.naturals 0:=by rw [endPosition,complete.context.order];omega
  let e:=loopTestAfter actualLocalSplitKernel u
  have eRun:runFrom actualLevelProgram A tape u 1=e:=
    loop_test_steps actualLocalSplitKernel A tape u complete.pc complete.context.status
  have epc:e.pc=controlLabel actualLocalSplitKernel 1100 (by decide):=by
    simp only [e,loopTestAfter,if_neg notLess]
  have eState:e={u with pc:=controlLabel actualLocalSplitKernel 1100 (by decide)}:=by
    simp only [e,loopTestAfter,if_neg notLess]
  have eMemory:e.memory=u.memory:=by rw [eState]
  have eNaturals:∀r,e.naturals r=u.naturals r:=by intro r;rw [eState]
  have eBits:e.usedBits=u.usedBits:=by rw [eState]
  have eNative:∀r,e.naturals r≤M:=by rw [eState];exact native
  have eCounters:CounterFrame actualLocalSplitKernel s e:=by rw [eState];exact counters
  have eControl:SweepControlFrame actualLocalSplitKernel u e:=by
    refine ⟨?_,?_,?_,?_⟩
    · rw [eState];exact complete.context.status
    · rw [eState]
    · intro r hr;rw [eState]
    · intro r hr;rw [eState]
  have eContext:SweepContext actualLocalSplitKernel e p d horizontal:=
    SweepContext.control_frame actualLocalSplitKernel u e p d horizontal complete.context eControl
  obtain ⟨children,partition,childSum,childCount⟩:=complete.refined
  have ePartition:MarkerPartition e.memory d.n d.markers children:=by
    rw [eMemory]
    simpa only [List.append_nil] using partition
  have eStorage:StorageInvariant e:=by rw [eState];exact complete.storage
  obtain ⟨tail,hTail,total,endNat,tailThrough,normalValue⟩:=suffix_all_paths_bounded_value
    actualLocalSplitKernel A tape e p.b M d.toSuffixData eContext.toSuffixContext layout hb eStorage epc
    res.suffix literal eNative children ePartition
  let out:=runFrom actualLevelProgram A tape e tail
  have values:out.naturals 23=0 → ∃nodes:List BlockNode,
      SweepContext actualLocalSplitKernel out p d.swapOutputs horizontal ∧
      MarkerPartition out.memory d.n d.markers nodes ∧ out.naturals 8=nodes.length ∧
      out.naturals 7≤p.entryCap ∧ out.usedBits=2*p.wordWidth*(out.naturals 7)+gridBits ∧
      (allScalar nodes=true → UpperTriangular (MultiplyVM.memoryMatrix d.n (out.naturals 9) out.memory)):=by
    intro normal
    have value:=normalValue normal
    have ctx:=suffix_value_sweep_context actualLocalSplitKernel e out p d horizontal _ _ eContext value
    have part:MarkerPartition out.memory d.n d.markers children:=by
      apply MarkerPartition.memory_frame e.memory out.memory d.n d.markers children ePartition
      intro i hi
      exact total.memory (d.markers+i) (markerOutside i hi)
    have n7:out.naturals 7=u.naturals 7:=(total.naturals 7 (by norm_num [SuffixStableNative])).trans (eNaturals 7)
    have n8:out.naturals 8=u.naturals 8:=(total.naturals 8 (by norm_num [SuffixStableNative])).trans (eNaturals 8)
    refine ⟨children,ctx,part,?_,?_,?_,?_⟩
    · exact n8.trans (by simpa only [List.append_nil] using childCount)
    · exact n7.trans_le complete.entry_cap
    · rw [n7]
      exact total.bits.trans (eBits.trans complete.bit_ledger)
    · intro scalar
      exact suffix_masked_return_terminal actualLocalSplitKernel e out p.b d.toSuffixData children _ _ value scalar
  have ret:AllPathsLevelReturn s out p d horizontal gridBits:=by
    refine ⟨total.pc,total.status,total.precision,total.flag,
      CounterFrame_trans actualLocalSplitKernel s e out eCounters total.counters,?_,?_,values,?_,?_,?_⟩
    · exact runFrom_storageInvariant actualLevelProgram A tape e eStorage tail
    · intro a ha
      exact (total.memory a ha.2.2).trans ((congrFun eMemory a).trans (frame.memory_prefix a ha.1))
    · exact (total.naturals 30 (by norm_num [SuffixStableNative])).trans eContext.zero
    · exact (total.naturals 31 (by norm_num [SuffixStableNative])).trans eContext.one
    · exact (total.naturals 29 (by norm_num [SuffixStableNative])).trans eContext.two
  have jumpPrefix:=runFrom_prefix_naturals_bound A tape u M 128 hM literal native
  have wideSuffix:∀t,t≤tail → ∀r,(runFrom actualLevelProgram A tape e t).naturals r≤M^(2^128):=by
    intro t ht r
    exact (tailThrough t ht r).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have later:=prefix_naturals_append A tape u e 1 tail (M^(2^128)) eRun
    (fun t ht r=>jumpPrefix t (by omega) r) wideSuffix
  have whole:=prefix_naturals_append A tape s u T (1+tail) (M^(2^128)) rfl through later
  have execution:runFrom actualLevelProgram A tape s (T+(1+tail))=out:=by
    rw [runFrom_add A tape s T (1+tail),runFrom_add A tape u 1 tail,eRun]
  refine ⟨T+(1+tail),by omega,?_,?_,whole⟩
  · rw [execution]
    exact ret
  · rw [execution]
    exact endNat

end SchurFormal.BFSLevelVM
