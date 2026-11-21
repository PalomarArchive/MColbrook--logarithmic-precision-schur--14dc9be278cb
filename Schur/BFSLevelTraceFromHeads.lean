module
public import Schur.BFSAllPathsInitialization
public import Schur.BFSInitializationTrace
public import Schur.DescriptorTraceFold
public import Schur.BFSDescriptorTrace
public import Schur.ActiveReturnUnique
public import Schur.BFSSweepNaturalResources
public import Schur.BFSSweepNumerics
public section
namespace SchurFormal.BFSLevelVM
open Operational SubdivisionValue BFSPhysical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 65536

structure LevelTraceLedger {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState actualLevelProgram) (p:Controls) (steps:ℕ):Prop where
  fits:traceAll (levelDescriptorFits (2*p.wordWidth) cap) A tape s steps
  charge:traceSum levelDescriptorCharge A tape s steps≤p.entryCap-s.naturals 7
  normal:(runFrom actualLevelProgram A tape s steps).naturals 23=0 →
    s.naturals 7≤(runFrom actualLevelProgram A tape s steps).naturals 7 ∧
    traceSum levelDescriptorCharge A tape s steps≤
      (runFrom actualLevelProgram A tape s steps).naturals 7-s.naturals 7

theorem level_trace_ledger_at_return {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState actualLevelProgram) (p:Controls) (first second:ℕ)
    (firstPC:(runFrom actualLevelProgram A tape s first).pc=controlLabel actualLocalSplitKernel 1199 (by decide))
    (firstStatus:(runFrom actualLevelProgram A tape s first).status=.running)
    (secondPC:(runFrom actualLevelProgram A tape s second).pc=controlLabel actualLocalSplitKernel 1199 (by decide))
    (secondStatus:(runFrom actualLevelProgram A tape s second).status=.running)
    (ledger:LevelTraceLedger A tape s p first):LevelTraceLedger A tape s p second:=by
  have same:=active_return_time_unique A tape s (controlLabel actualLocalSplitKernel 1199 (by decide))
    30 (level_code_1199 actualLocalSplitKernel) first second firstPC firstStatus secondPC secondStatus
  rw [←same]
  exact ledger

theorem level_trace_exists_of_heads {inputOrder cap:ℕ}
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
    (noSuffix:∀q:MachineState actualLevelProgram,q.pc=controlLabel actualLocalSplitKernel 1100 (by decide) →
      ∀steps,traceSum levelDescriptorCharge A tape q steps=0 ∧
        traceAll (levelDescriptorFits (2*p.wordWidth) cap) A tape q steps)
    (head:∀initial pre node rest current,
      AllPathsSweepInvariant initial current p d horizontal old gridBits M pre (node::rest) →
      ∃steps≤allPathParentBudget p node.order,
        traceAll (levelDescriptorFits (2*p.wordWidth) cap) A tape current steps ∧
        ((AllPathsSweepAbort p (runFrom actualLevelProgram A tape current steps) ∧
          traceSum levelDescriptorCharge A tape current steps≤p.entryCap-current.naturals 7) ∨
         (AllPathsSweepInvariant initial (runFrom actualLevelProgram A tape current steps)
            p d horizontal old gridBits M (pre++[node]) rest ∧
          current.naturals 7≤(runFrom actualLevelProgram A tape current steps).naturals 7 ∧
          traceSum levelDescriptorCharge A tape current steps≤
            (runFrom actualLevelProgram A tape current steps).naturals 7-current.naturals 7))):
    ∃steps,(runFrom actualLevelProgram A tape s steps).pc=controlLabel actualLocalSplitKernel 1199 (by decide) ∧
      (runFrom actualLevelProgram A tape s steps).status=.running ∧ LevelTraceLedger A tape s p steps:=by
  let TI:=8*d.n*d.n+24*d.n+63
  let u:=runFrom actualLevelProgram A tape s TI
  obtain ⟨inv,_,_,_⟩:=all_paths_level_initialization A tape s p d horizontal old gridBits M hpc ctx partition
    count used ledger storage native layout initLayout res.suffix.two frameRoom snapshotRoom literal
  have initialTrace:=level_initialization_trace A tape s d.n (2*p.wordWidth) hpc ctx.status ctx.order
  have initialized:=level_initialized_context actualLocalSplitKernel A tape s p d horizontal hpc ctx storage
  have entries:u.naturals 7=s.naturals 7:=initialized.2.2.1
  let I:=fun pre rest current=>AllPathsSweepInvariant u current p d horizontal old gridBits M pre rest
  obtain ⟨T,_,sweepFit,sweepOutcome⟩:=trace_potential_parent_fold A tape levelDescriptorCharge
    (levelDescriptorFits (2*p.wordWidth) cap) (fun q=>q.naturals 7) p.entryCap
    (fun node=>allPathParentBudget p node.order) I (AllPathsSweepAbort p)
    (fun _ _ _ h=>h.entry_cap) (head u) old [] u inv
  let v:=runFrom actualLevelProgram A tape u T
  have initialZero:traceSum levelDescriptorCharge A tape s TI=0:=initialTrace.1
  have initialFit:traceAll (levelDescriptorFits (2*p.wordWidth) cap) A tape s TI:=initialTrace.2
  rcases sweepOutcome with aborted|complete
  · have execution:runFrom actualLevelProgram A tape s (TI+T)=v:=runFrom_add A tape s TI T
    refine ⟨TI+T,?_,?_,?_⟩
    · rw [execution];exact aborted.1.pc
    · rw [execution];exact aborted.1.status
    refine ⟨traceAll_add _ A tape s TI T initialFit sweepFit,?_,?_⟩
    · rw [traceSum_add,initialZero,zero_add]
      exact aborted.2.trans_eq (congrArg (fun z=>p.entryCap-z) entries)
    · intro normal
      rw [execution,aborted.1.flag] at normal
      cases normal
  have completeInv:AllPathsSweepInvariant u v p d horizontal old gridBits M old []:=by
    simpa only [I,List.nil_append] using complete.1
  have startMono:u.naturals 7≤v.naturals 7:=complete.2.1
  have sweepCharge:traceSum levelDescriptorCharge A tape u T≤v.naturals 7-u.naturals 7:=complete.2.2
  have endPosition:v.naturals 3=d.n:=completeInv.start.trans completeInv.snapshot.order_sum
  have notLess:¬v.naturals 3<v.naturals 0:=by rw [endPosition,completeInv.context.order];omega
  let e:=loopTestAfter actualLocalSplitKernel v
  have eRun:runFrom actualLevelProgram A tape v 1=e:=loop_test_steps actualLocalSplitKernel A tape v completeInv.pc completeInv.context.status
  have eState:e={v with pc:=controlLabel actualLocalSplitKernel 1100 (by decide)}:=by
    simp only [e,loopTestAfter,if_neg notLess]
  have eContext:SweepContext actualLocalSplitKernel e p d horizontal:=
    SweepContext.control_frame actualLocalSplitKernel v e p d horizontal completeInv.context
      (by rw [eState];exact ⟨completeInv.context.status,rfl,fun _ _=>rfl,fun _ _=>rfl⟩)
  obtain ⟨children,part,_,_⟩:=completeInv.refined
  have ePart:MarkerPartition e.memory d.n d.markers children:=by
    rw [eState]
    simpa only [List.append_nil] using part
  obtain ⟨tail,_,total,_,_,_⟩:=suffix_all_paths_bounded_value actualLocalSplitKernel A tape e p.b M d.toSuffixData
    eContext.toSuffixContext suffixLayout numeric.precision
    (by rw [eState];exact completeInv.storage) (by rw [eState]) res.suffix literal
    (by rw [eState];exact completeInv.native) children ePart
  let out:=runFrom actualLevelProgram A tape e tail
  have suffixZero:=noSuffix e (by rw [eState]) tail
  have loopAvoid:∀i,i<1 → (runFrom actualLevelProgram A tape v i).pc≠4419:=by
    intro i hi
    have zero:i=0:=by omega
    subst i
    change v.pc≠4419
    rw [completeInv.pc]
    decide
  have loopZero:=traceSum_zero_of_no_hook 4419 192 196 A tape v 1 loopAvoid
  have loopFit:=traceAll_fits_of_no_hook 4419 192 196 (2*p.wordWidth) A tape v 1 loopAvoid
  change traceSum levelDescriptorCharge A tape v 1=0 at loopZero
  change traceAll (levelDescriptorFits (2*p.wordWidth) cap) A tape v 1 at loopFit
  have afterFit:traceAll (levelDescriptorFits (2*p.wordWidth) cap) A tape v (1+tail):=by
    apply traceAll_add _ A tape v 1 tail loopFit
    rw [eRun]
    exact suffixZero.2
  have fullFit:=traceAll_add _ A tape s TI (T+(1+tail)) initialFit
    (traceAll_add _ A tape u T (1+tail) sweepFit afterFit)
  have traceEquality:traceSum levelDescriptorCharge A tape s (TI+(T+(1+tail)))=
      traceSum levelDescriptorCharge A tape u T:=by
    rw [traceSum_add levelDescriptorCharge A tape s TI (T+(1+tail)),initialZero,zero_add]
    change traceSum levelDescriptorCharge A tape u (T+(1+tail))=traceSum levelDescriptorCharge A tape u T
    rw [traceSum_add levelDescriptorCharge A tape u T (1+tail),
      traceSum_add levelDescriptorCharge A tape v 1 tail,eRun,loopZero,suffixZero.1,add_zero,add_zero]
  have outputEntries:out.naturals 7=v.naturals 7:=
    (total.naturals 7 (by norm_num [SuffixStableNative])).trans (by rw [eState])
  have execution:runFrom actualLevelProgram A tape s (TI+(T+(1+tail)))=out:=by
    rw [runFrom_add A tape s TI (T+(1+tail)),runFrom_add A tape u T (1+tail),runFrom_add A tape v 1 tail,eRun]
  refine ⟨TI+(T+(1+tail)),?_,?_,fullFit,?_,?_⟩
  · rw [execution];exact total.pc
  · rw [execution];exact total.status
  · rw [traceEquality]
    have bounded:=completeInv.entry_cap
    rw [←entries]
    omega
  · intro _
    rw [execution,outputEntries,traceEquality,←entries]
    exact ⟨startMono,sweepCharge⟩

end SchurFormal.BFSLevelVM
