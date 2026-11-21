module
public import Schur.MainHeapSetupProperties
public import Schur.MainSimpleControl
public import Schur.MainInitialOutputCall
public import Schur.RequestedVMHypotheses
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 800000

@[expose] noncomputable def constantPrepStart (s:MachineState mainProgram):MachineState mainProgram:=
  let nn:=Function.update s.naturals (mainN 21) (s.naturals (cacheTable 190)+s.naturals (cacheN 0))
  {s with pc:=mainEntry 4,naturals:=nn}

theorem constant_prep_start_step {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 467) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=constantPrepStart s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_467,constantPrepStart,naturalOperation]

theorem constant_prep_start_context (s:MachineState mainProgram) (n kd kp:ℕ)
    (h:MainScheduleContext s n kd kp):MainScheduleContext (constantPrepStart s) n kd kp:=
  main_schedule_context_low_update s n kd kp h 21 (by decide) _ _

theorem constant_prep_return_code:mainProgram.code (mainEmbedding_4.labels 410)=.jump (mainPC 470):=by
  exact main_return_code_4

theorem initial_output_return_code:mainProgram.code (mainEmbedding_5.labels 250)=.jump (mainPC 550):=by
  exact main_return_code_5

theorem main_heap_preparation_entry {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (n kd kp:ℕ) (hv:Valid n kd kp)
    (hpc:s.pc=mainPC 467) (h:MainScheduleContext s n kd kp):
    let b:=requestedPrecision n kd kp
    let p:=requestParameters n kd kp
    let out:=runFrom mainProgram A tape s (33*p.J+16*n^2+5*n+132)
    MainScheduleContext out n kd kp ∧ out.pc=mainPC 550 ∧ out.usedBits=s.usedBits ∧
      out.memory=initialOutputMemory s.memory 0 n (roundBits b 0) (roundBits b 1) ∧
      (∀j:Fin 17,out.naturals (heapBaseRegister j)=j.val*BFSHeap.stride n) ∧
      out.naturals (cacheN 700)=n^3 ∧
      realValue (out.reals (cacheR 4))=samplerReducedLog b p.J 2 ∧
      realValue (out.reals (cacheR 5))=samplerRoundedPi b p.J ∧
      ∀j:Fin 128,j≠4 → j≠5 → out.reals (cacheR j)=s.reals (cacheR j):=by
  let b:=requestedPrecision n kd kp
  let p:=requestParameters n kd kp
  let start:=constantPrepStart s
  have cs:MainScheduleContext start n kd kp:=constant_prep_start_context s n kd kp h
  have enter:=constant_prep_start_step A tape s hpc h.status
  have ep:start.pc=mainEmbedding_4.labels 0:=by
    apply Fin.ext
    change familyLabelStart mainSources 4=familyLabelStart mainSources 4+0
    omega
  have terms:start.naturals (mainN 21)=p.J:=by
    change s.naturals (cacheTable 190)+s.naturals (cacheN 0)=p.J
    rw [h.zero,Nat.add_zero,h.values]
    exact scheduleValue_series n kd kp hv
  have numerical:=requested_vm_hypotheses n kd kp 1 b hv (by decide) hv.1 le_rfl
  let q:=runFrom mainProgram A tape start (33*p.J+61)
  have prep:=main_constant_prep_call A tape start b p.J numerical.precision numerical.series
    ep cs.status cs.precision terms numerical.scaled
  have cq:MainScheduleContext q n kd kp:=main_schedule_context_cached start q n kd kp cs prep.1
  let r:MachineState mainProgram:={q with pc:=mainPC 470}
  have qr:runFrom mainProgram A tape q 1=r:=by
    have qpc:q.pc=mainEmbedding_4.labels 410:=prep.2.1
    have code:mainProgram.code q.pc=.jump (mainPC 470):=by rw [qpc,constant_prep_return_code]
    exact main_jump_one A tape q _ cq.status code
  have cr:MainScheduleContext r n kd kp:=main_schedule_context_pc q _ n kd kp cq
  let heap:=heapSetup r n
  have heapRun:=main_heap_setup_steps A tape r n kd kp hv rfl cr
  have ch:MainScheduleContext heap n kd kp:=heap_setup_context r n kd kp cr
  have layout:=heap_setup_basis_layout r n
  have heapEntry:heap.pc=mainEmbedding_5.labels 0:=by
    apply Fin.ext
    change familyLabelStart mainSources 5=familyLabelStart mainSources 5+0
    omega
  let result:=runFrom mainProgram A tape heap (16*n^2+5*n+22)
  have output:=main_initial_output_call A tape heap n kd kp heapEntry ch layout.2.2.1
    layout.2.2.2.1 layout.2.2.2.2.1 layout.2.2.2.2.2.1 layout.2.2.2.2.2.2
  let out:MachineState mainProgram:={result with pc:=mainPC 550}
  have endStep:runFrom mainProgram A tape result 1=out:=by
    have rpc:result.pc=mainEmbedding_5.labels 250:=output.2.1
    have rs:result.status=.running:=output.1.status
    have code:mainProgram.code result.pc=.jump (mainPC 550):=by rw [rpc,initial_output_return_code]
    exact main_jump_one A tape result _ rs code
  have total:33*p.J+16*n^2+5*n+132=
      1+((33*p.J+61)+(1+(46+((16*n^2+5*n+22)+1)))):=by omega
  have execution:runFrom mainProgram A tape s (33*p.J+16*n^2+5*n+132)=out:=by
    rw [total,runFrom_add,enter,runFrom_add,runFrom_add,qr,runFrom_add,heapRun,runFrom_add,endStep]
  have runResult:runFrom mainProgram A tape s (33*(requestParameters n kd kp).J+16*n^2+5*n+132)=out:=execution
  dsimp only
  simp only [runResult]
  have realCache:=heap_setup_real_cache r n
  have finalContext:MainScheduleContext out n kd kp:=
    main_schedule_context_pc result (mainPC 550) n kd kp output.1
  have finalBits:out.usedBits=s.usedBits:=by
    calc
      out.usedBits=result.usedBits:=rfl
      _=heap.usedBits:=output.2.2.1
      _=q.usedBits:=rfl
      _=start.usedBits:=prep.1.bits
      _=s.usedBits:=rfl
  refine ⟨finalContext,rfl,finalBits,?_,?_,?_,?_,?_,?_⟩
  · exact output.2.2.2.1.trans (congrArg (fun mem=>initialOutputMemory mem 0 n (roundBits b 0) (roundBits b 1)) prep.1.memory)
  · intro j
    exact (output.2.2.2.2.2.2.2 _).trans (layout.1 j)
  · exact (output.2.2.2.2.2.2.2 700).trans layout.2.1
  · rw [output.2.2.2.2.2.2.1 4,realCache.1]
    exact prep.2.2.1
  · rw [output.2.2.2.2.2.2.1 5,realCache.2.1]
    exact prep.2.2.2
  · intro j hj4 hj5
    rw [output.2.2.2.2.2.2.1 j,realCache.2.2 j hj4 hj5,prep.1.cacheR j]
    rfl

end SchurFormal.MainVM
