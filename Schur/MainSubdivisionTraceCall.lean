module
public import Schur.MainAllPathsRepeatLoop
public import Schur.MainAllPathsRepeatInitial
public import Schur.MainSubdivisionAllPathsReturn
public import Schur.MainSweepNaturalResources
public import Schur.SubroutineChosenBounds
public import Schur.SelectedPrecision
public import Schur.MainAllPathsRepeatTrace
public import Schur.MainRangeTraceRelation
public import Schur.MainSubdivisionSetupTraceZero
public section
namespace SchurFormal.MainVM
open MainProof Operational BFSLevelVM BFSRepeatVM SubdivisionValue BFSPhysical NativeControl.Compiler ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

theorem main_subdivision_all_paths_trace {n cap : ℕ} (tape : FairBitTape cap)
    (A : Matrix (Fin n) (Fin n) ℂ) (s : MachineState mainProgram)
    (kd kp : ℕ) (hv : Valid n kd kp) (config : MainRootConfiguration (n:=n) tape s kd kp)
    (i0 : I0Memory n (requestedPrecision n kd kp) s.memory)
    (native : ∀r,s.naturals r≤mainNativeEnvelope n kd kp)
    (room : 2*(requestParameters n kd kp).mU*n^3+2*(requestParameters n kd kp).mG≤cap)
    (traceAtReturn :
      let p:=requestedSubdivisionControls n kd kp (requestedPrecision n kd kp)
      ∀j nodes q,MainAllPathsRepeatState p n (requestParameters n kd kp).D
        (2*(requestParameters n kd kp).mG) (mainNativeEnvelope n kd kp) j nodes q →
      ∀T,
        (runFrom actualLevelProgram A tape (repeatPreparedProjection q) T).pc=
          controlLabel actualLocalSplitKernel 1199 (by decide) →
        (runFrom actualLevelProgram A tape (repeatPreparedProjection q) T).status=.running →
        LevelTraceLedger A tape (repeatPreparedProjection q) p T) :
    ∃T≤33+(requestParameters n kd kp).D*
        (allPathsLevelBudget (requestedSubdivisionControls n kd kp (requestedPrecision n kd kp)) n+7)+8,
      let out:=runFrom mainProgram A tape s T
      MainSubdivisionAllPathsReturn out n kd kp ∧ StorageInvariant out ∧
      (∀r,out.naturals r≤mainNativeEnvelope n kd kp) ∧
      (∀t,t≤T → ∀r,(runFrom mainProgram A tape s t).naturals r≤mainNativeEnvelope n kd kp^(2^128)) ∧
      traceAll (mainDescriptorFits (2*(requestParameters n kd kp).mU) cap) A tape s T ∧
      traceSum (fun q=>AdaptiveHistory.rangeRequestCharge (mainRangeRequest q)) A tape s T≤n^3-n*n := by
  let b:=requestedPrecision n kd kp
  let p:=requestedSubdivisionControls n kd kp b
  let M:=mainNativeEnvelope n kd kp
  let t:=subdivisionSetup s b
  let u : MachineState actualSubdivisionProgram:=projectState mainEmbedding_9.toRegisterEmbedding 0 t
  have hM:2≤M:=by have h:=(main_envelope_basic n kd kp hv).1;omega
  have literalMain:NativeLiteralBound mainProgram M:=
    fixed_native_literal_bound mainProgram M (main_envelope_basic n kd kp hv).2.2.1
  have literal:NativeLiteralBound actualSubdivisionProgram M:=(main_subdivision_literal_bounds M literalMain).1
  have setup:=subdivisionSetup_steps A tape s b config.pc config.context.status config.context.precision
  have context:=subdivision_setup_context s b n kd kp config.context
  have tNative:=subdivision_setup_natural_reset s b M config.context.zero native
  have tStore:StorageInvariant t:=by
    have h:=runFrom_storageInvariant mainProgram A tape s config.storage 33
    rwa [setup] at h
  have uNative:∀r,u.naturals r≤M:=fun r=>tNative (mainEmbedding_9.naturals r)
  have uStore:StorageInvariant u:=projectState_storageInvariant mainEmbedding_9.toRegisterEmbedding 0 t tStore
  have ready:=main_all_paths_repeat_initial tape A s kd kp hv config i0 native
  have resources:∀j,SweepNaturalResources p (mainRepeatData n p.magnitude j) M:=by
    intro j
    exact main_sweep_natural_resources n kd kp p.magnitude (levelHorizontal j) (levelHorizontal j) hv
  have snapshot:∀j,(mainRepeatData n p.magnitude j).snapshot+2*(n+1)≤M:=by
    intro j
    have space:=sweep_heap_region_room n M (main_envelope_heap_capacity n kd kp hv) .snapshot
    change BFSHeap.base n .snapshot+2*(n+1)≤M
    nlinarith only [space]
  obtain ⟨T,hT,pc,hs,safe,store,reset,through,normal⟩:=main_all_paths_repeat_loop A tape p n
    (requestParameters n kd kp).D (2*(requestParameters n kd kp).mG) M
    (main_requested_sweep_numerics n kd kp b hv le_rfl) resources snapshot room literal u rfl context.status uNative uStore ready
  let src : MachineState actualSubdivisionProgram:=runFrom actualSubdivisionProgram A tape u T
  let dst : MachineState mainProgram:=runFrom mainProgram A tape t T
  have srcPC:src.pc=repeatLabel actualLocalSplitKernel 19 (by decide):=pc
  have srcStatus:src.status=.running:=hs
  have startPC:t.pc=mainEmbedding_9.labels 0:=rfl
  have hf:=kernel_subroutine_call mainEmbedding_9 (repeatLabel actualLocalSplitKernel 19 (by decide)) 30
    (repeat_code_19 actualLocalSplitKernel) (fun _ h=>h) A tape t T startPC ⟨srcPC,srcStatus⟩
  have small:M≤M^(2^128):=by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 1≤M by omega) (show 1≤2^128 by decide)
  have bounded:=subroutine_chosen_natural_bounds mainEmbedding_9
    (repeatLabel actualLocalSplitKernel 19 (by decide)) 30 (repeat_code_19 actualLocalSplitKernel)
    (fun _ h=>h) A tape t T M (M^(2^128)) startPC tNative small ⟨srcPC,srcStatus⟩ reset through
  have dstPC:dst.pc=mainEmbedding_9.labels (repeatLabel actualLocalSplitKernel 19 (by decide)):=hf.1
  have dstStatus:dst.status=.running:=hf.2.1
  have memory:dst.memory=src.memory:=hf.2.2.1
  have natural (i : Fin 256):dst.naturals (mainEmbedding_9.naturals i)=src.naturals i:=hf.2.2.2.2.2.2.1 i
  have natural9:dst.naturals (mainN 9)=src.naturals 9:=natural 9
  have natural54:dst.naturals (mainN 54)=src.naturals 54:=natural 54
  have natural23:dst.naturals (mainN 23)=src.naturals 23:=natural 23
  have nc:∀j,dst.naturals (cacheN j)=t.naturals (cacheN j):=by
    intro j
    exact hf.2.2.2.2.2.2.2.2 _ (main_block_natural_cache_disjoint 9 mainEmbedding_9 (fun _=>rfl) j)
  have precision:dst.precision=some b:=runFrom_precision_eq_some mainProgram A tape t b context.precision T
  let out : MachineState mainProgram:={dst with pc:=mainPC 850}
  have jump:runFrom mainProgram A tape dst 1=out:=by
    apply main_jump_one A tape dst (mainPC 850) dstStatus
    rw [dstPC]
    exact main_return_code_9
  have execution:runFrom mainProgram A tape s (33+(T+1))=out:=by
    rw [runFrom_add,setup,runFrom_add,jump]
  have setupBound:=subdivision_setup_natural_bounds A tape s b M config.pc config.context.status config.context.precision
    config.context.zero hM literalMain native
  have setupPrefix:∀c,c≤33 → ∀r,(runFrom mainProgram A tape s c).naturals r≤M^(2^128):=by
    intro c hc r
    exact (setupBound.2 c hc r).trans (Nat.pow_le_pow_right (show 1≤M by omega) (by decide))
  have jumpPrefix:∀c,c≤1 → ∀r,(runFrom mainProgram A tape dst c).naturals r≤M^(2^128):=by
    intro c hc r
    exact runFrom_prefix_naturals_bound A tape dst M 128 hM literalMain bounded.1 c (by omega) r
  have tailPrefix:=prefix_naturals_append A tape t dst T 1 (M^(2^128)) rfl bounded.2 jumpPrefix
  have allPrefix:=prefix_naturals_append A tape s t 33 (T+1) (M^(2^128)) setup setupPrefix tailPrefix
  have repeatTrace:=main_all_paths_repeat_trace A tape p n (requestParameters n kd kp).D
    (2*(requestParameters n kd kp).mG) M (main_requested_sweep_numerics n kd kp b hv le_rfl)
    resources snapshot room literal traceAtReturn u rfl context.status ready T srcPC srcStatus
  have relation:StateRelation mainEmbedding_9.toRegisterEmbedding u t:=projectState_relation _ 0 t startPC
  have active:=runFrom_prefix_avoids_halt A tape u T srcStatus (repeatLabel actualLocalSplitKernel 19 (by decide))
    30 (repeat_code_19 actualLocalSplitKernel)
  have childCharge:=traceSum_subroutine mainEmbedding_9 A tape u t relation 4439 192 196 T
    (fun i hi _=>active i hi)
  have childFits:=traceAll_subroutine_fits mainEmbedding_9 A tape u t relation 4439 192 196 (2*p.wordWidth) T
    (fun i hi _=>active i hi) repeatTrace.1
  change traceSum mainDescriptorCharge A tape t T=traceSum (descriptorCharge 4439 192 196) A tape u T at childCharge
  change traceAll (mainDescriptorFits (2*p.wordWidth) cap) A tape t T at childFits
  have avoidSetup:∀i,i<33 → (runFrom mainProgram A tape s i).pc≠mainEmbedding_9.labels 4439:=by
    intro i hi
    rw [(subdivision_setup_prefix_controls A tape s b config.pc config.context.status config.context.precision i hi).1]
    exact main_control_misses_range_descriptor _
  have setupZero:=traceSum_zero_of_no_hook (mainEmbedding_9.labels 4439) (mainN 192) (mainN 196) A tape s 33 avoidSetup
  have setupFits:=traceAll_fits_of_no_hook (mainEmbedding_9.labels 4439) (mainN 192) (mainN 196)
    (2*p.wordWidth) A tape s 33 avoidSetup
  have avoidJump:∀i,i<1 → (runFrom mainProgram A tape dst i).pc≠mainEmbedding_9.labels 4439:=by
    intro i hi eq
    have z:i=0:=by omega
    subst i
    change dst.pc=mainEmbedding_9.labels 4439 at eq
    rw [dstPC] at eq
    have same:=mainEmbedding_9.labels.injective eq
    have bad:=congrArg Fin.val same
    change (19:ℕ)=4439 at bad
    omega
  have jumpZero:=traceSum_zero_of_no_hook (mainEmbedding_9.labels 4439) (mainN 192) (mainN 196) A tape dst 1 avoidJump
  have jumpFits:=traceAll_fits_of_no_hook (mainEmbedding_9.labels 4439) (mainN 192) (mainN 196)
    (2*p.wordWidth) A tape dst 1 avoidJump
  change traceSum mainDescriptorCharge A tape s 33=0 at setupZero
  change traceSum mainDescriptorCharge A tape dst 1=0 at jumpZero
  have allFits:traceAll (mainDescriptorFits (2*p.wordWidth) cap) A tape s (33+(T+1)):=by
    apply traceAll_add _ A tape s 33 (T+1) setupFits
    rw [setup]
    exact traceAll_add _ A tape t T 1 childFits jumpFits
  have chargeEquality:traceSum mainDescriptorCharge A tape s (33+(T+1))=
      traceSum (descriptorCharge 4439 192 196) A tape u T:=by
    rw [traceSum_add,setupZero,zero_add,setup,traceSum_add,jumpZero,add_zero,childCharge]
  have wholeCharge:traceSum (fun q=>AdaptiveHistory.rangeRequestCharge (mainRangeRequest q))
      A tape s (33+(T+1))≤n^3-n*n:=by
    have same:(fun q=>AdaptiveHistory.rangeRequestCharge (mainRangeRequest q))=mainDescriptorCharge:=
      funext main_charge_eq_descriptor
    rw [same,chargeEquality]
    have entry7:u.naturals 7=n*n:=by
      have inputs:=main_subdivision_setup_inputs s n kd kp hv config.context config.heap config.entries
        config.cap config.upper config.lower config.logTwo config.pi
      exact inputs.entries
    exact repeatTrace.2.trans_eq (by rw [entry7];rfl)
  have result:MainSubdivisionAllPathsReturn out n kd kp:=by
    refine ⟨main_context_transport t out n kd kp context dstStatus (precision.trans context.precision.symm) nc,rfl,?_,?_,?_⟩
    · change I0Memory n b dst.memory
      rw [memory]
      exact safe
    · have cacheFrame:dst.naturals (heapBaseRegister 16)=t.naturals (heapBaseRegister 16):=nc (⟨528,by decide⟩:Fin 1024)
      have setupFrame:t.naturals (heapBaseRegister 16)=s.naturals (heapBaseRegister 16):=
        subdivision_setup_cache_naturals s b (⟨528,by decide⟩:Fin 1024)
      exact cacheFrame.trans (setupFrame.trans (config.heap 16))
    · intro flag
      have zero:src.naturals 23=0:=natural23.symm.trans flag
      obtain ⟨tri,qroom,troom⟩:=normal zero
      refine ⟨?_,?_,?_⟩
      · change UpperTriangular (MultiplyVM.memoryMatrix n (dst.naturals (mainN 9)) dst.memory)
        rw [memory,natural9]
        exact tri
      · change dst.naturals (mainN 54)+2*n*n≤BFSHeap.base n .output
        rw [natural54]
        exact qroom
      · change dst.naturals (mainN 9)+2*n*n≤BFSHeap.base n .output
        rw [natural9]
        exact troom
  refine ⟨33+(T+1),?_,?_,?_,?_,allPrefix,allFits,wholeCharge⟩
  · change 33+(T+1)≤33+(requestParameters n kd kp).D*(allPathsLevelBudget p n+7)+8
    have bound:T≤(requestParameters n kd kp).D*(allPathsLevelBudget p n+7)+7:=hT
    omega
  · rw [execution]
    exact result
  · exact runFrom_storageInvariant mainProgram A tape s config.storage _
  · rw [execution]
    exact bounded.1

end SchurFormal.MainVM

