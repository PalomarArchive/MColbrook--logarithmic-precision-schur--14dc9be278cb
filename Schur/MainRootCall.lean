module
public import Schur.MainCallCache
public import Schur.RootInitializationKernel
public import Schur.RootInitializationPartition
public import Schur.RootInitializationLinkedBounds
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem main_root_initialization_call {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (n kd kp basis markers cells:ℕ) (ax ay:BinaryFloat)
    (hpc:s.pc=mainEmbedding_8.labels 0) (h:MainScheduleContext s n kd kp)
    (hn:s.naturals (mainN 32)=n) (hbase:s.naturals (mainN 33)=basis)
    (hm:s.naturals (mainN 34)=markers) (hc:s.naturals (mainN 35)=cells)
    (hx:s.reals (mainR 4)=ax) (hy:s.reals (mainR 5)=ay):
    let out:=runFrom mainProgram A tape s (5*n+28)
    MainScheduleContext out n kd kp ∧ out.pc=mainEmbedding_8.labels 99 ∧
      out.usedBits=s.usedBits ∧
      out.memory=RootInitializationVM.rootInitializedMemory s.memory
        (requestedPrecision n kd kp) n basis markers cells ax ay ∧
      (∀j,out.naturals (cacheN j)=s.naturals (cacheN j)) ∧
      ∀j,out.reals (cacheR j)=s.reals (cacheR j):=by
  let src:=projectState mainEmbedding_8.toRegisterEmbedding 0 s
  let b:=requestedPrecision n kd kp
  have value:=RootInitializationVM.root_initial_entry_return A tape src b n basis markers cells ax ay
    (requestedPrecision_ge_two n kd kp) rfl h.status h.precision hn hbase hm hc hx hy
  have hf:=kernel_subroutine_call mainEmbedding_8 99 35 RootInitializationVM.root_code_99
    (fun _ h=>h) A tape s (5*n+28) hpc ⟨value.2.1,value.1.status⟩
  have cacheNat:∀j,(runFrom mainProgram A tape s (5*n+28)).naturals (cacheN j)=s.naturals (cacheN j):=by
    intro j
    exact hf.2.2.2.2.2.2.2.2 _ (main_block_natural_cache_disjoint 8 mainEmbedding_8 (fun _=>rfl) j)
  refine ⟨main_context_transport s _ n kd kp h hf.2.1
    (hf.2.2.2.1.trans (value.1.precision.trans h.precision.symm)) cacheNat,hf.1,
    hf.2.2.2.2.1.trans value.2.2.1,hf.2.2.1.trans value.2.2.2,cacheNat,?_⟩
  intro j
  exact hf.2.2.2.2.2.2.2.1 _ (main_block_real_cache_disjoint 8 mainEmbedding_8 (fun _=>rfl) j)

end SchurFormal.MainVM
