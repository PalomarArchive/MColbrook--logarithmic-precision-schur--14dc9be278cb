module
public import Schur.MainGridSetupProperties
public import Schur.MainGridCallBounds
public import Schur.MainSimpleControl
public section
namespace SchurFormal.MainVM
open Operational RandomWordVM NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

theorem main_grid_return_code:mainProgram.code (mainEmbedding_7.labels 60)=.jump (mainPC 680):=by
  exact main_return_code_7

theorem main_grid_run_entry {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:FairBitTape cap)
    (s:MachineState mainProgram) (n kd kp start:ℕ) (hv:Valid n kd kp)
    (hpc:s.pc=mainPC 621) (h:MainScheduleContext s n kd kp)
    (he:s.naturals (mainN 137)=n*n)
    (hspacing:realValue (s.reals (cacheR 1))=(requestParameters n kd kp).gridStep)
    (hbits:s.usedBits=start) (hcap:start+2*(requestParameters n kd kp).mG≤cap)
    (storage:StorageInvariant s):
    let p:=requestParameters n kd kp
    let out:=runFrom mainProgram A tape s (10*p.mG+38)
    MainScheduleContext out n kd kp ∧ out.pc=mainPC 680 ∧
      out.usedBits=start+2*p.mG ∧ out.memory=s.memory ∧
      realValue (out.reals (mainR 9))=8*(2:ℝ)^(-(p.H:ℤ))*((readWord tape start p.mG:ℝ)/(2:ℝ)^p.mG) ∧
      realValue (out.reals (mainR 10))=8*(2:ℝ)^(-(p.H:ℤ))*((readWord tape (start+p.mG) p.mG:ℝ)/(2:ℝ)^p.mG) ∧
      (∀j:Fin 128,out.reals (cacheR j)=s.reals (cacheR j)) ∧
      out.naturals (cacheN 600)=n*n ∧
      ∀j:Fin 17,out.naturals (heapBaseRegister j)=s.naturals (heapBaseRegister j):=by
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
  have execution:runFrom mainProgram A tape s (10*p.mG+38)=out:=by
    rw [show 10*p.mG+38=3+((10*p.mG+34)+1) by omega,runFrom_add,entry,runFrom_add,tail]
  have runResult:runFrom mainProgram A tape s (10*(requestParameters n kd kp).mG+38)=out:=execution
  dsimp only
  simp only [runResult]
  refine ⟨main_schedule_context_pc result (mainPC 680) n kd kp call.1,rfl,call.2.2.1,
    call.2.2.2.1.trans setup.2.2.1,?_,?_,?_,?_,?_⟩
  · exact (call.2.2.2.2.1.trans (by rw [GridOffsetsVM.grid_spacing_dyadic])).trans rfl
  · exact (call.2.2.2.2.2.1.trans (by rw [GridOffsetsVM.grid_spacing_dyadic])).trans rfl
  · intro j
    exact (call.2.2.2.2.2.2.2 j).trans (setup.2.2.2.2.2.2 j)
  · exact (call.2.2.2.2.2.2.1 600).trans setup.2.2.2.1
  · intro j
    have h600:heapBaseRegister j≠cacheN 600:=by
      intro hh
      have hv:=congrArg Fin.val (cacheN_injective hh)
      change 512+j.val=600 at hv
      have hj:=j.isLt
      omega
    have hn:heapBaseRegister j≠mainN 16:=cacheN_ne_mainN _ _
    have frames:prepared.naturals (heapBaseRegister j)=s.naturals (heapBaseRegister j):=by
      simp [prepared,gridSetup,gridSetupOp621,gridSetupOp622,gridSetupOp623,Function.update_apply,h600,hn]
    exact (call.2.2.2.2.2.2.1 _).trans frames

end SchurFormal.MainVM
