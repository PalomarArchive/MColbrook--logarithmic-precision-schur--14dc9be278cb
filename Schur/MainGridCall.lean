module
public import Schur.MainCallCache
public import Schur.GridOffsetsKernel
public import Schur.GridOffsetsBounds
public import Schur.MainGridPowerBound
public section
namespace SchurFormal.MainVM
open Operational RandomWordVM NativeControl NativeControl.Compiler NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem main_grid_offset_call {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:FairBitTape cap)
    (s:MachineState mainProgram) (n kd kp start:ℕ) (hv:Valid n kd kp)
    (hpc:s.pc=mainEmbedding_7.labels 0) (h:MainScheduleContext s n kd kp)
    (hm:s.naturals (mainN 16)=(requestParameters n kd kp).mG)
    (hused:s.usedBits=start) (hcap:start+2*(requestParameters n kd kp).mG≤cap)
    (storage:StorageInvariant s)
    (hstep:realValue (s.reals (mainR 8))=(2:ℝ)^(3-((requestParameters n kd kp).H:ℤ))):
    let p:=requestParameters n kd kp
    let out:=runFrom mainProgram A tape s (10*p.mG+34)
    MainScheduleContext out n kd kp ∧ out.pc=mainEmbedding_7.labels 60 ∧
      out.usedBits=start+2*p.mG ∧ out.memory=s.memory ∧
      realValue (out.reals (mainR 9))=(2:ℝ)^(3-(p.H:ℤ))*((readWord tape start p.mG:ℝ)/(2:ℝ)^p.mG) ∧
      realValue (out.reals (mainR 10))=(2:ℝ)^(3-(p.H:ℤ))*((readWord tape (start+p.mG) p.mG:ℝ)/(2:ℝ)^p.mG) ∧
      (∀j,out.naturals (cacheN j)=s.naturals (cacheN j)) ∧
      ∀j,out.reals (cacheR j)=s.reals (cacheR j):=by
  let p:=requestParameters n kd kp
  let b:=requestedPrecision n kd kp
  let src:=projectState mainEmbedding_7.toRegisterEmbedding 0 s
  have represent:=PrecisionSchedule.directPrecision_representation p.toData b le_rfl
  have hmb:p.mG≤b:=by omega
  have value:=GridOffsetsVM.grid_entry_return A tape src start p.mG b p.H rfl h.status
    h.precision hm hused hcap (requestedPrecision_ge_two n kd kp) hmb
    (projectState_storageInvariant mainEmbedding_7.toRegisterEmbedding 0 s storage) hstep
  have hf:=kernel_subroutine_call mainEmbedding_7 60 24 GridOffsetsVM.grid_code_60
    (fun _ h=>h) A tape s (10*p.mG+34) hpc ⟨value.pc,value.status⟩
  have cacheNat:∀j,(runFrom mainProgram A tape s (10*p.mG+34)).naturals (cacheN j)=s.naturals (cacheN j):=by
    intro j
    exact hf.2.2.2.2.2.2.2.2 _ (main_block_natural_cache_disjoint 7 mainEmbedding_7 (fun _=>rfl) j)
  refine ⟨main_context_transport s _ n kd kp h hf.2.1
    (hf.2.2.2.1.trans (value.precision.trans h.precision.symm)) cacheNat,hf.1,
    hf.2.2.2.2.1.trans value.bits,hf.2.2.1.trans value.memory,?_,?_,cacheNat,?_⟩
  · exact (congrArg realValue (hf.2.2.2.2.2.1 ⟨9,by change 9<16;decide⟩)).trans value.alpha
  · exact (congrArg realValue (hf.2.2.2.2.2.1 ⟨10,by change 10<16;decide⟩)).trans value.beta
  · intro j
    exact hf.2.2.2.2.2.2.2.1 _ (main_block_real_cache_disjoint 7 mainEmbedding_7 (fun _=>rfl) j)

end SchurFormal.MainVM
