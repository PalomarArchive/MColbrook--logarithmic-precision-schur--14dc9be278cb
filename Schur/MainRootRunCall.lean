module
public import Schur.MainRootCall
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

theorem main_root_initialization_bounded_call {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (n kd kp basis markers cells:ℕ) (ax ay:BinaryFloat)
    (hpc:s.pc=mainEmbedding_8.labels 0) (h:MainScheduleContext s n kd kp)
    (hn:s.naturals (mainN 32)=n) (hbase:s.naturals (mainN 33)=basis)
    (hm:s.naturals (mainN 34)=markers) (hc:s.naturals (mainN 35)=cells)
    (hx:s.reals (mainR 4)=ax) (hy:s.reals (mainR 5)=ay)
    (M:ℕ) (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hstride:2*(n+1)≤M) (hend:basis+2*(n+1)*n≤M) (hcell:cells+3≤M):
    let out:=runFrom mainProgram A tape s (5*n+28)
    MainScheduleContext out n kd kp ∧ out.pc=mainEmbedding_8.labels 99 ∧
      out.usedBits=s.usedBits ∧
      out.memory=RootInitializationVM.rootInitializedMemory s.memory
        (requestedPrecision n kd kp) n basis markers cells ax ay ∧
      (∀j,out.naturals (cacheN j)=s.naturals (cacheN j)) ∧
      (∀j,out.reals (cacheR j)=s.reals (cacheR j)) ∧
      (∀r,out.naturals r≤M) ∧
      (∀t,t≤5*n+28 → ∀r,(runFrom mainProgram A tape s t).naturals r≤M^(2^17)):=by
  let src:=projectState mainEmbedding_8.toRegisterEmbedding 0 s
  let b:=requestedPrecision n kd kp
  have value:=RootInitializationVM.root_initial_entry_return A tape src b n basis markers cells ax ay
    (requestedPrecision_ge_two n kd kp) rfl h.status h.precision hn hbase hm hc hx hy
  have bounds:=linked_root_initialization_natural_bounds mainEmbedding_8 (fun _ h=>h) A tape s b n basis markers cells M (5*n+28)
    (requestedPrecision_ge_two n kd kp) hpc h.status h.precision hn hbase hm hc hM hNat hstride hend hcell
    value.2.1 value.1.status
  obtain ⟨context,pc,bits,memory,nc,rc⟩:=main_root_initialization_call A tape s n kd kp basis markers cells ax ay
    hpc h hn hbase hm hc hx hy
  exact ⟨context,pc,bits,memory,nc,rc,bounds.2,bounds.1⟩

end SchurFormal.MainVM
