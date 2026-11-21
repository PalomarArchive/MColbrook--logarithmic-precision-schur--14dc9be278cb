module
public import Schur.MainGridCall
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeControl.Compiler NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

theorem main_grid_offset_natural_bounds {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:FairBitTape cap)
    (s:MachineState mainProgram) (n kd kp start M:ℕ)
    (hpc:s.pc=mainEmbedding_7.labels 0) (h:MainScheduleContext s n kd kp)
    (hm:s.naturals (mainN 16)=(requestParameters n kd kp).mG)
    (hused:s.usedBits=start) (hcap:start+2*(requestParameters n kd kp).mG≤cap)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hpow:2^((requestParameters n kd kp).mG)≤M):
    (∀r,(runFrom mainProgram A tape s (10*(requestParameters n kd kp).mG+34)).naturals r≤M) ∧
      ∀t,t≤10*(requestParameters n kd kp).mG+34 → ∀r,(runFrom mainProgram A tape s t).naturals r≤M^(2^6):=by
  let p:=requestParameters n kd kp
  let b:=requestedPrecision n kd kp
  let src:=projectState mainEmbedding_7.toRegisterEmbedding 0 s
  have repr:=PrecisionSchedule.directPrecision_representation p.toData b le_rfl
  have hmb:p.mG≤b:=by omega
  have bounds:=GridOffsetsVM.grid_entry_natural_bounds A tape src start p.mG b M rfl h.status
    h.precision hm hused hcap (requestedPrecision_ge_two n kd kp) hmb hM
    (fun i=>hNat (mainEmbedding_7.naturals i)) hpow
  let initialized:=GridOffsetsVM.gridInitialize src
  have srcWidth:src.naturals 16=p.mG:=hm
  have width:initialized.naturals 3=p.mG:=by
    simpa [initialized,GridOffsetsVM.gridInitialize] using srcWidth
  let paired:=runFrom GridOffsetsVM.gridProgram A tape initialized (10*p.mG+29)
  have pair:=GridOffsetsVM.grid_pair_call A tape initialized start p.mG b rfl h.status h.precision width
    hused hcap (requestedPrecision_ge_two n kd kp) hmb
  have finish:runFrom GridOffsetsVM.gridProgram A tape src (10*p.mG+34)=GridOffsetsVM.gridFinish paired b:=by
    rw [show 10*p.mG+34=2+((10*p.mG+29)+3) by omega,runFrom_add,
      GridOffsetsVM.grid_initialize_steps A tape src rfl h.status,runFrom_add,
      GridOffsetsVM.grid_finish_steps A tape paired b pair.pc pair.status pair.precision]
  have status:(runFrom GridOffsetsVM.gridProgram A tape src (10*p.mG+34)).status=.running:=by
    rw [finish]
    exact pair.status
  constructor
  · exact subroutine_return_naturals_bound mainEmbedding_7 60 24 GridOffsetsVM.grid_code_60
      (fun _ h=>h) A tape s (10*p.mG+34) M hpc status hNat bounds.1
  · exact subroutine_prefix_naturals_bound mainEmbedding_7 60 24 GridOffsetsVM.grid_code_60
      (fun _ h=>h) A tape s (10*p.mG+34) (M^(2^6)) hpc status
      (fun i=>(hNat i).trans (Nat.le_self_pow (by decide) M)) bounds.2

end SchurFormal.MainVM
