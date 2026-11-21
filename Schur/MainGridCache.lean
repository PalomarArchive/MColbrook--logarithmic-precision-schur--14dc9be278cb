module
public import Schur.MainGridRun
public section
namespace SchurFormal.MainVM
open Operational RandomWordVM NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

theorem main_grid_run_cache_naturals {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:FairBitTape cap)
    (s:MachineState mainProgram) (n kd kp start:ℕ) (hv:Valid n kd kp)
    (hpc:s.pc=mainPC 621) (h:MainScheduleContext s n kd kp)
    (he:s.naturals (mainN 137)=n*n)
    (hspacing:realValue (s.reals (cacheR 1))=(requestParameters n kd kp).gridStep)
    (hbits:s.usedBits=start) (hcap:start+2*(requestParameters n kd kp).mG≤cap)
    (storage:StorageInvariant s):
    ∀j:Fin 1024,j≠600 →
      (runFrom mainProgram A tape s (10*(requestParameters n kd kp).mG+38)).naturals (cacheN j)=
        s.naturals (cacheN j):=by
  let p:=requestParameters n kd kp
  let b:=requestedPrecision n kd kp
  let prepared:=gridSetup s b
  have entry:=gridSetup_steps A tape s b hpc h.status h.precision
  have setup:=main_grid_setup_values s n kd kp hv h he hspacing
  have context:MainScheduleContext prepared n kd kp:=grid_setup_context s b n kd kp h
  have preparedStorage:StorageInvariant prepared:=by
    have hs:=runFrom_storageInvariant mainProgram A tape s storage 3
    rwa [entry] at hs
  let result:=runFrom mainProgram A tape prepared (10*p.mG+34)
  have call:=main_grid_offset_call A tape prepared n kd kp start hv setup.1 context
    setup.2.2.2.2.1 (setup.2.1.trans hbits) hcap preparedStorage setup.2.2.2.2.2.1
  let out:MachineState mainProgram:={result with pc:=mainPC 680}
  have tail:runFrom mainProgram A tape result 1=out:=by
    have pc:result.pc=mainEmbedding_7.labels 60:=call.2.1
    have status:result.status=.running:=call.1.status
    have code:mainProgram.code result.pc=.jump (mainPC 680):=by rw [pc,main_grid_return_code]
    exact main_jump_one A tape result _ status code
  have runResult:runFrom mainProgram A tape s (10*(requestParameters n kd kp).mG+38)=out:=by
    rw [show 10*(requestParameters n kd kp).mG+38=3+((10*p.mG+34)+1) by dsimp only [p];omega,
      runFrom_add,entry,runFrom_add,tail]
  intro j hj
  rw [runResult]
  have h600:cacheN j≠cacheN 600:=fun hh=>hj (cacheN_injective hh)
  have hn:cacheN j≠mainN 16:=cacheN_ne_mainN _ _
  have frame:prepared.naturals (cacheN j)=s.naturals (cacheN j):=by
    simp only [prepared,gridSetup,gridSetupOp621,gridSetupOp622,gridSetupOp623,
      Function.update_apply,h600,hn,ite_false]
  exact (call.2.2.2.2.2.2.1 j).trans frame

end SchurFormal.MainVM
