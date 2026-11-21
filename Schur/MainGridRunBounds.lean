module
public import Schur.MainGridRun
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeControl.Compiler NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

theorem grid_setup_naturals (s:MachineState mainProgram) (b M:ℕ)
    (hNat:∀r,s.naturals r≤M) (hz:s.naturals (cacheN 0)=0):
    ∀r,(gridSetup s b).naturals r≤M:=by
  have h94:cacheTable 94≠cacheN 600:=by
    intro hh
    have hv:=congrArg Fin.val (cacheN_injective hh)
    change 16+94=600 at hv
    omega
  have h0:cacheN 0≠cacheN 600:=fun hh=>by have:=cacheN_injective hh;cases this
  intro r
  simp only [gridSetup,gridSetupOp621,gridSetupOp622,gridSetupOp623,naturalOperation,
    Function.update_apply,h94,h0,hz,Nat.add_zero,ite_false,ite_true]
  split_ifs <;> exact hNat _

theorem main_grid_run_natural_bounds {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:FairBitTape cap)
    (s:MachineState mainProgram) (n kd kp start:ℕ) (hv:Valid n kd kp)
    (hpc:s.pc=mainPC 621) (h:MainScheduleContext s n kd kp)
    (he:s.naturals (mainN 137)=n*n)
    (hspacing:realValue (s.reals (cacheR 1))=(requestParameters n kd kp).gridStep)
    (hbits:s.usedBits=start) (hcap:start+2*(requestParameters n kd kp).mG≤cap)
    (storage:StorageInvariant s) (hNat:∀r,s.naturals r≤mainNativeEnvelope n kd kp):
    let cost:=10*(requestParameters n kd kp).mG+38
    (∀r,(runFrom mainProgram A tape s cost).naturals r≤mainNativeEnvelope n kd kp) ∧
      ∀t,t≤cost → ∀r,(runFrom mainProgram A tape s t).naturals r≤mainNativeEnvelope n kd kp^(2^6):=by
  let M:=mainNativeEnvelope n kd kp
  let p:=requestParameters n kd kp
  let b:=requestedPrecision n kd kp
  have hM:2≤M:=by have:=(main_envelope_basic n kd kp hv).1;omega
  have literal:=fixed_native_literal_bound mainProgram M (main_envelope_basic n kd kp hv).2.2.1
  let prepared:=gridSetup s b
  have entry:=gridSetup_steps A tape s b hpc h.status h.precision
  have setup:=main_grid_setup_values s n kd kp hv h he hspacing
  have context:MainScheduleContext prepared n kd kp:=grid_setup_context s b n kd kp h
  have np:∀r,prepared.naturals r≤M:=grid_setup_naturals s b M hNat h.zero
  have preparedStorage:StorageInvariant prepared:=by
    have hs:=runFrom_storageInvariant mainProgram A tape s storage 3
    rwa [entry] at hs
  let result:=runFrom mainProgram A tape prepared (10*p.mG+34)
  have call:=main_grid_offset_call A tape prepared n kd kp start hv setup.1 context
    setup.2.2.2.2.1 (setup.2.1.trans hbits) hcap preparedStorage setup.2.2.2.2.2.1
  have bounds:=main_grid_offset_natural_bounds A tape prepared n kd kp start M setup.1 context
    setup.2.2.2.2.1 (setup.2.1.trans hbits) hcap hM np (main_envelope_grid_word_power n kd kp hv)
  let out:MachineState mainProgram:={result with pc:=mainPC 680}
  have tail:runFrom mainProgram A tape result 1=out:=by
    have pc:result.pc=mainEmbedding_7.labels 60:=call.2.1
    have status:result.status=.running:=call.1.status
    have code:mainProgram.code result.pc=.jump (mainPC 680):=by rw [pc,main_grid_return_code]
    exact main_jump_one A tape result _ status code
  have total:10*p.mG+38=3+((10*p.mG+34)+1):=by omega
  have execution:runFrom mainProgram A tape s (10*p.mG+38)=out:=by
    rw [total,runFrom_add,entry,runFrom_add,tail]
  have small (u:MachineState mainProgram) (count:ℕ) (hc:count≤6) (hn:∀r,u.naturals r≤M):
      ∀t,t≤count → ∀r,(runFrom mainProgram A tape u t).naturals r≤M^(2^6):=by
    intro t ht r
    exact runFrom_prefix_naturals_bound A tape u M 6 hM literal hn t (by omega) r
  constructor
  · change ∀r,(runFrom mainProgram A tape s (10*p.mG+38)).naturals r≤M
    rw [execution]
    exact bounds.1
  · change ∀t,t≤10*p.mG+38 → ∀r,(runFrom mainProgram A tape s t).naturals r≤M^(2^6)
    rw [total]
    exact prefix_naturals_append A tape s prepared 3 ((10*p.mG+34)+1) (M^(2^6)) entry
      (small s 3 (by decide) hNat)
      (prefix_naturals_append A tape prepared result (10*p.mG+34) 1 (M^(2^6)) rfl
        bounds.2 (small result 1 (by decide) bounds.1))

end SchurFormal.MainVM
