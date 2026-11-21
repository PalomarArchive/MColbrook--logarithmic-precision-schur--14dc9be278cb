module
public import Schur.MainFinalOutputProperties
public import Schur.MainExceptionalMemory
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeControl.Compiler ExplicitSchedule ControlGrowth QRFactorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem main_final_normal_run {cap n:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState mainProgram) (kd kp qbase tbase:ℕ) (hv:Valid n kd kp)
    (hpc:s.pc=mainPC 850) (ctx:MainScheduleContext s n kd kp)
    (hflag:s.naturals (mainN 23)=0)
    (hq:s.naturals (mainN 54)=qbase) (ht:s.naturals (mainN 9)=tbase)
    (ho:s.naturals (heapBaseRegister 16)=BFSHeap.base n .output)
    (hqSep:qbase+2*n*n≤BFSHeap.base n .output)
    (htSep:tbase+2*n*n≤BFSHeap.base n .output)
    (hNat:∀r,s.naturals r≤mainNativeEnvelope n kd kp):
    let out:=runFrom mainProgram A tape s (48*n^2+46)
    out.status=.halted (BFSHeap.base n .output) ∧
      out.precision=some (requestedPrecision n kd kp) ∧ out.usedBits=s.usedBits ∧
      representedOutput (n:=n) out=
        (factorMemoryMatrix n s.memory qbase,factorMemoryMatrix n s.memory tbase) ∧
      (∀r,out.naturals r≤mainNativeEnvelope n kd kp) ∧
      ∀u,u≤48*n^2+46 → ∀r,(runFrom mainProgram A tape s u).naturals r≤mainNativeEnvelope n kd kp^(2^48):=by
  let b:=requestedPrecision n kd kp
  let M:=mainNativeEnvelope n kd kp
  let first:MachineState mainProgram:={s with pc:=mainPC 851}
  have efirst:runFrom mainProgram A tape s 1=first:=main_final_normal_test A tape s n kd kp ctx hpc hflag
  have firstContext:MainScheduleContext first n kd kp:=main_schedule_context_pc s (mainPC 851) n kd kp ctx
  let prepared:=finalOutputPrepared first n
  have esetup:runFrom mainProgram A tape s 6=prepared:=by
    rw [show 6=1+5 by decide,runFrom_add,efirst,
      finalOutputSetup_steps A tape first b rfl firstContext.status firstContext.precision,
      final_output_setup_value first b n kd kp hv firstContext]
  have inputs:=final_output_prepared_inputs first n
  have preparedContext:=final_output_prepared_context first n kd kp firstContext
  have pn:prepared.naturals (mainN 32)=n:=inputs.2.1
  have pm:prepared.naturals (mainN 33)=1:=inputs.2.2.1
  have pq:prepared.naturals (mainN 34)=qbase:=inputs.2.2.2.1.trans hq
  have pt:prepared.naturals (mainN 35)=tbase:=inputs.2.2.2.2.1.trans ht
  have po:prepared.naturals (mainN 36)=BFSHeap.base n .output:=inputs.2.2.2.2.2.1.trans ho
  have hM:4≤M:=by have hh:=(main_envelope_basic n kd kp hv).1;omega
  have order:s.naturals (cacheTable 0)=n:=(ctx.values 0).trans (scheduleValue_order n kd kp hv)
  have nM:n≤M:=by rw [←order];exact hNat _
  have preparedNat:∀r,prepared.naturals r≤M:=final_output_prepared_naturals first n M hNat nM (by omega)
  have literal:NativeLiteralBound mainProgram M:=fixed_native_literal_bound mainProgram M (main_envelope_basic n kd kp hv).2.2.1
  have bounds:=main_normal_output_natural_bounds A tape prepared n kd kp qbase tbase (BFSHeap.base n .output)
    M hv.1 inputs.1 preparedContext pn pm pq pt po hqSep htSep hM preparedNat
    (main_output_native_room n kd kp hv) literal
  have call:=main_normal_output_halt A tape prepared n kd kp qbase tbase (BFSHeap.base n .output)
    inputs.1 preparedContext pn pm pq pt po hqSep htSep
  let out:=runFrom mainProgram A tape prepared (48*n^2+40)
  have execution:runFrom mainProgram A tape s (48*n^2+46)=out:=by
    rw [show 48*n^2+46=6+(48*n^2+40) by omega,runFrom_add,esetup]
  have early:=runFrom_prefix_naturals_bound A tape s M 48 (by omega) literal hNat
  have rest:∀u,u≤48*n^2+40 → ∀r,(runFrom mainProgram A tape prepared u).naturals r≤M^(2^48):=by
    intro u hu r
    exact (bounds.2 u hu r).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have allPrefix:=prefix_naturals_append A tape s prepared 6 (48*n^2+40) (M^(2^48)) esetup
    (fun u hu r=>early u (by omega) r) rest
  dsimp only
  rw [execution]
  refine ⟨call.1,call.2.1.trans preparedContext.precision,call.2.2.1,call.2.2.2,bounds.1,?_⟩
  simpa only [show 6+(48*n^2+40)=48*n^2+46 by omega] using allPrefix

theorem main_final_exception_run {cap n:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState mainProgram) (kd kp:ℕ) (hv:Valid n kd kp)
    (hpc:s.pc=mainPC 850) (ctx:MainScheduleContext s n kd kp)
    (hflag:s.naturals (mainN 23)≠0)
    (hI0:I0Memory n (requestedPrecision n kd kp) s.memory)
    (hNat:∀r,s.naturals r≤mainNativeEnvelope n kd kp):
    let out:=runFrom mainProgram A tape s 2
    out.status=.halted 0 ∧ out.precision=some (requestedPrecision n kd kp) ∧
      representedOutput (n:=n) out=(1,0) ∧
      (∀r,out.naturals r≤mainNativeEnvelope n kd kp) ∧
      ∀u,u≤2 → ∀r,(runFrom mainProgram A tape s u).naturals r≤mainNativeEnvelope n kd kp^(2^48):=by
  let out:MachineState mainProgram:={s with pc:=mainPC 940,status:=.halted 0}
  have execution:runFrom mainProgram A tape s 2=out:=main_final_exception_test A tape s n kd kp ctx hpc hflag
  have hM:2≤mainNativeEnvelope n kd kp:=by have hh:=(main_envelope_basic n kd kp hv).1;omega
  have literal:=fixed_native_literal_bound mainProgram (mainNativeEnvelope n kd kp)
    (main_envelope_basic n kd kp hv).2.2.1
  have through:=runFrom_prefix_naturals_bound A tape s (mainNativeEnvelope n kd kp) 48 hM literal hNat
  dsimp only
  rw [execution]
  exact ⟨rfl,ctx.precision,represented_pair_of_i0 out (requestedPrecision n kd kp)
    (requestedPrecision_ge_two n kd kp) rfl hI0,hNat,fun u hu r=>through u (by omega) r⟩

end SchurFormal.MainVM
