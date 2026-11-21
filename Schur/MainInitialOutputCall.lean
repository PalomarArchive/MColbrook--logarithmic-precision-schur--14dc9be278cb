module
public import Schur.MainCallCache
public import Schur.OutputAssemblyInitial
public import Schur.OutputAssemblyLinkedBounds
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem main_initial_output_call {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (n kd kp:ℕ)
    (hpc:s.pc=mainEmbedding_5.labels 0) (h:MainScheduleContext s n kd kp)
    (hn:s.naturals (mainN 32)=n) (hmode:s.naturals (mainN 33)=0)
    (hq:s.naturals (mainN 34)=0) (ht:s.naturals (mainN 35)=0) (ho:s.naturals (mainN 36)=0):
    let out:=runFrom mainProgram A tape s (16*n^2+5*n+22)
    MainScheduleContext out n kd kp ∧ out.pc=mainEmbedding_5.labels 250 ∧
      out.usedBits=s.usedBits ∧
      out.memory=initialOutputMemory s.memory 0 n
        (roundBits (requestedPrecision n kd kp) 0) (roundBits (requestedPrecision n kd kp) 1) ∧
      outputMatrix out.memory 0 n 0=1 ∧ outputMatrix out.memory 0 n 1=0 ∧
      (∀j,out.reals (cacheR j)=s.reals (cacheR j)) ∧
      ∀j,out.naturals (cacheN j)=s.naturals (cacheN j):=by
  let src:=projectState mainEmbedding_5.toRegisterEmbedding 0 s
  let b:=requestedPrecision n kd kp
  have value:=OutputAssemblyVM.output_initial_entry A tape src b n 0 0 0
    rfl h.status h.precision hn hmode hq ht ho
  have hf:=kernel_subroutine_call mainEmbedding_5 250 36 OutputAssemblyVM.output_code_250
    (fun _ h=>h) A tape s (16*n^2+5*n+22) hpc ⟨value.2.1,value.1.status⟩
  have cacheNat:∀j,(runFrom mainProgram A tape s (16*n^2+5*n+22)).naturals (cacheN j)=s.naturals (cacheN j):=by
    intro j
    exact hf.2.2.2.2.2.2.2.2 _ (main_block_natural_cache_disjoint 5 mainEmbedding_5 (fun _=>rfl) j)
  have context:=main_context_transport s _ n kd kp h hf.2.1
    (hf.2.2.2.1.trans (value.1.precision.trans h.precision.symm)) cacheNat
  have memory:=(hf.2.2.1.trans value.2.2.2)
  have matrices:=OutputAssemblyVM.output_initial_matrices A tape src b n 0 0 0
    (requestedPrecision_ge_two n kd kp) rfl h.status h.precision hn hmode hq ht ho
  refine ⟨context,hf.1,hf.2.2.2.2.1.trans value.2.2.1,memory,?_,?_,?_,cacheNat⟩
  · rw [hf.2.2.1]
    exact matrices.1
  · rw [hf.2.2.1]
    exact matrices.2
  · intro j
    exact hf.2.2.2.2.2.2.2.1 _ (main_block_real_cache_disjoint 5 mainEmbedding_5 (fun _=>rfl) j)

end SchurFormal.MainVM
