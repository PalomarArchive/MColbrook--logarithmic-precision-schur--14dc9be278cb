module
public import Schur.MainFinalOutputSetup
public import Schur.MainNormalOutputBounds
public section
namespace SchurFormal.MainVM
open Operational ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

@[expose] noncomputable def finalOutputPrepared (s:MachineState mainProgram) (n:ℕ):MachineState mainProgram:=
  let nn:=Function.update (Function.update (Function.update (Function.update
    (Function.update s.naturals (mainN 32) n) (mainN 33) 1)
      (mainN 34) (s.naturals (mainN 54))) (mainN 35) (s.naturals (mainN 9)))
        (mainN 36) (s.naturals (heapBaseRegister 16))
  {s with pc:=mainEntry 10,naturals:=nn}

theorem final_output_setup_value (s:MachineState mainProgram) (b n kd kp:ℕ)
    (hv:Valid n kd kp) (ctx:MainScheduleContext s n kd kp):
    finalOutputSetup s b=finalOutputPrepared s n:=by
  have order:s.naturals (cacheTable 0)=n:=(ctx.values 0).trans (scheduleValue_order n kd kp hv)
  have z32:=cacheN_ne_mainN 0 32
  have z33:=cacheN_ne_mainN 0 33
  have z34:=cacheN_ne_mainN 0 34
  have z35:=cacheN_ne_mainN 0 35
  have z36:=cacheN_ne_mainN 0 36
  have o32:=cacheN_ne_mainN 1 32
  have h32:heapBaseRegister 16≠mainN 32:=cacheN_ne_mainN _ _
  have h33:heapBaseRegister 16≠mainN 33:=cacheN_ne_mainN _ _
  have h34:heapBaseRegister 16≠mainN 34:=cacheN_ne_mainN _ _
  have h35:heapBaseRegister 16≠mainN 35:=cacheN_ne_mainN _ _
  apply main_state_ext
  all_goals simp [finalOutputSetup,finalOutputSetupOp851,finalOutputSetupOp852,
    finalOutputSetupOp853,finalOutputSetupOp854,finalOutputSetupOp855,finalOutputPrepared,
    Function.update_apply,naturalOperation,order,ctx.zero,ctx.one,
    z32,z33,z34,z35,z36,o32,h32,h33,h34,h35,mainN_injective.eq_iff]

theorem final_output_prepared_context (s:MachineState mainProgram) (n kd kp:ℕ)
    (ctx:MainScheduleContext s n kd kp):MainScheduleContext (finalOutputPrepared s n) n kd kp:=by
  have hs:(finalOutputPrepared s n).status=.running:=ctx.status
  have hp:(finalOutputPrepared s n).precision=s.precision:=rfl
  apply main_context_transport s (finalOutputPrepared s n) n kd kp ctx hs hp
  intro j
  simp only [finalOutputPrepared,Function.update_apply,cacheN_ne_mainN,ite_false]

theorem final_output_prepared_inputs (s:MachineState mainProgram) (n:ℕ):
    let out:=finalOutputPrepared s n
    out.pc=mainEmbedding_10.labels 0 ∧ out.naturals (mainN 32)=n ∧
      out.naturals (mainN 33)=1 ∧ out.naturals (mainN 34)=s.naturals (mainN 54) ∧
      out.naturals (mainN 35)=s.naturals (mainN 9) ∧
      out.naturals (mainN 36)=s.naturals (heapBaseRegister 16) ∧
      out.memory=s.memory ∧ out.usedBits=s.usedBits:=by
  refine ⟨?_,?_,?_,?_,?_,?_,rfl,rfl⟩
  · apply Fin.ext
    change familyLabelStart mainSources 10=familyLabelStart mainSources 10+0
    omega
  all_goals simp [finalOutputPrepared,Function.update_apply,mainN_injective.eq_iff]

theorem final_output_prepared_naturals (s:MachineState mainProgram) (n M:ℕ)
    (hNat:∀r,s.naturals r≤M) (hn:n≤M) (hM:1≤M):
    ∀r,(finalOutputPrepared s n).naturals r≤M:=by
  intro r
  simp only [finalOutputPrepared,Function.update_apply]
  split_ifs <;> first | exact hn | exact hM | exact hNat _

theorem main_final_normal_test {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:FairBitTape cap)
    (s:MachineState mainProgram) (n kd kp:ℕ) (ctx:MainScheduleContext s n kd kp)
    (hpc:s.pc=mainPC 850) (hflag:s.naturals (mainN 23)=0):
    runFrom mainProgram A tape s 1={s with pc:=mainPC 851}:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,ctx.status,main_code_850,hflag,ctx.zero]

theorem main_final_exception_test {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:FairBitTape cap)
    (s:MachineState mainProgram) (n kd kp:ℕ) (ctx:MainScheduleContext s n kd kp)
    (hpc:s.pc=mainPC 850) (hflag:s.naturals (mainN 23)≠0):
    runFrom mainProgram A tape s 2={s with pc:=mainPC 940,status:=.halted 0}:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,ctx.status,main_code_850,main_code_940,hflag,ctx.zero]

end SchurFormal.MainVM
