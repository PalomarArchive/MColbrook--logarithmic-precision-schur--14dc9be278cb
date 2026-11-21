module
public import Schur.MainSubdivisionSetupProperties
public import Schur.QRStorageFrame
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

structure MainSubdivisionSetupReturn (initial current : MachineState mainProgram)
    (n kd kp : ℕ) : Prop where
  context : MainScheduleContext current n kd kp
  pc : current.pc=mainEmbedding_9.labels 0
  memory : current.memory=initial.memory
  bits : current.usedBits=initial.usedBits
  cacheN : ∀j,current.naturals (cacheN j)=initial.naturals (cacheN j)
  cacheR : ∀j,current.reals (cacheR j)=initial.reals (cacheR j)
  storage : StorageInvariant current

theorem main_subdivision_setup_entry {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState mainProgram) (n kd kp : ℕ) (hv : Valid n kd kp)
    (hpc : s.pc=mainPC 720) (ctx : MainScheduleContext s n kd kp)
    (storage : StorageInvariant s) (hNat : ∀j,s.naturals j≤mainNativeEnvelope n kd kp) :
    let out:=runFrom mainProgram A tape s 33
    MainSubdivisionSetupReturn s out n kd kp ∧
      (∀j,out.naturals j≤mainNativeEnvelope n kd kp) ∧
      ∀t,t≤33 → ∀j,(runFrom mainProgram A tape s t).naturals j≤mainNativeEnvelope n kd kp^(2^48) := by
  let b:=requestedPrecision n kd kp
  let M:=mainNativeEnvelope n kd kp
  have execution:=subdivisionSetup_steps A tape s b hpc ctx.status ctx.precision
  have metadata:=subdivision_setup_metadata s b
  have bounds:=subdivision_setup_natural_bounds A tape s b M hpc ctx.status ctx.precision ctx.zero
    (by have h:=(main_envelope_basic n kd kp hv).1;omega)
    (fixed_native_literal_bound mainProgram M (main_envelope_basic n kd kp hv).2.2.1) hNat
  have st:=runFrom_storageInvariant mainProgram A tape s storage 33
  dsimp only
  refine ⟨?_,?_,bounds.2⟩
  · rw [execution]
    exact ⟨subdivision_setup_context s b n kd kp ctx,rfl,metadata.1,metadata.2.1,
      subdivision_setup_cache_naturals s b,subdivision_setup_cache_reals s b,
      by rwa [execution] at st⟩
  · rw [execution]
    exact bounds.1

end SchurFormal.MainVM
