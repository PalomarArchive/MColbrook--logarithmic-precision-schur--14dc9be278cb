module
public import Schur.MainFinalOutputProperties
public section
namespace SchurFormal.MainVM
open Operational ExplicitSchedule ControlGrowth QRFactorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

theorem main_final_normal_value {cap n:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState mainProgram) (kd kp qbase tbase:ℕ) (hv:Valid n kd kp)
    (hpc:s.pc=mainPC 850) (ctx:MainScheduleContext s n kd kp)
    (hflag:s.naturals (mainN 23)=0)
    (hq:s.naturals (mainN 54)=qbase) (ht:s.naturals (mainN 9)=tbase)
    (ho:s.naturals (heapBaseRegister 16)=BFSHeap.base n .output)
    (hqSep:qbase+2*n*n≤BFSHeap.base n .output)
    (htSep:tbase+2*n*n≤BFSHeap.base n .output):
    let out:=runFrom mainProgram A tape s (48*n^2+46)
    out.status=.halted (BFSHeap.base n .output) ∧
      out.precision=some (requestedPrecision n kd kp) ∧ out.usedBits=s.usedBits ∧
      representedOutput (n:=n) out=
        (factorMemoryMatrix n s.memory qbase,factorMemoryMatrix n s.memory tbase):=by
  let b:=requestedPrecision n kd kp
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
  have call:=main_normal_output_halt A tape prepared n kd kp qbase tbase (BFSHeap.base n .output)
    inputs.1 preparedContext pn pm pq pt po hqSep htSep
  let out:=runFrom mainProgram A tape prepared (48*n^2+40)
  have execution:runFrom mainProgram A tape s (48*n^2+46)=out:=by
    rw [show 48*n^2+46=6+(48*n^2+40) by omega,runFrom_add,esetup]
  dsimp only
  rw [execution]
  exact ⟨call.1,call.2.1.trans preparedContext.precision,call.2.2.1,call.2.2.2⟩

end SchurFormal.MainVM
