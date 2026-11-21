module
public import Schur.MainScalarPreparation
public import Schur.MainHeapPreparationBounds
public import Schur.MainFormationSetupProperties
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

@[expose] noncomputable def mainFormationPreparationCost (n kd kp:ℕ):ℕ:=
  parameterPlan.cost (initialTable n kd kp)+449+
    (3*gammaExponent n kd kp+10)+(3*(requestParameters n kd kp).H+12)+
    (3*thresholdExponent n kd kp+12)+
    (33*(requestParameters n kd kp).J+16*n^2+5*n+132)

structure MainReadyToForm (s:MachineState mainProgram) (n kd kp:ℕ):Prop where
  context:MainScheduleContext s n kd kp
  pc:s.pc=mainPC 550
  bits:s.usedBits=0
  memory:s.memory=initialOutputMemory (fun _=>floatZero) 0 n
    (roundBits (requestedPrecision n kd kp) 0) (roundBits (requestedPrecision n kd kp) 1)
  heap:∀j:Fin 17,s.naturals (heapBaseRegister j)=j.val*BFSHeap.stride n
  cap:s.naturals (cacheN 700)=n^3
  gamma:realValue (s.reals (cacheR 0))=(requestParameters n kd kp).gamma
  grid:realValue (s.reals (cacheR 1))=(requestParameters n kd kp).gridStep
  positive:realValue (s.reals (cacheR 2))=magnitudeR (requestParameters n kd kp)^100/4
  negative:realValue (s.reals (cacheR 3))=-(magnitudeR (requestParameters n kd kp)^100/4)
  logTwo:realValue (s.reals (cacheR 4))=samplerReducedLog (requestedPrecision n kd kp) (requestParameters n kd kp).J 2
  pi:realValue (s.reals (cacheR 5))=samplerRoundedPi (requestedPrecision n kd kp) (requestParameters n kd kp).J
  storage:StorageInvariant s

theorem main_formation_preparation_entry {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (n kd kp:ℕ) (hv:Valid n kd kp):
    ∃steps≤mainFormationPreparationCost n kd kp,
      MainReadyToForm (runFrom mainProgram A tape (SchurFormal.initialState mainProgram n kd kp) steps) n kd kp ∧
      (∀r,(runFrom mainProgram A tape (SchurFormal.initialState mainProgram n kd kp) steps).naturals r≤mainNativeEnvelope n kd kp) ∧
      ∀t,t≤steps → ∀r,(runFrom mainProgram A tape (SchurFormal.initialState mainProgram n kd kp) t).naturals r≤
        mainNativeEnvelope n kd kp^(2^48):=by
  let initial:=SchurFormal.initialState mainProgram n kd kp
  let M:=mainNativeEnvelope n kd kp
  obtain ⟨tp,htp,prepared,np,through⟩:=main_scalar_preparation_entry A tape n kd kp hv
  let s:=runFrom mainProgram A tape initial tp
  let length:=33*(requestParameters n kd kp).J+16*n^2+5*n+132
  let out:=runFrom mainProgram A tape s length
  have heap:=main_heap_preparation_entry A tape s n kd kp hv prepared.pc prepared.context
  have bounds:=main_heap_preparation_natural_bounds A tape s n kd kp hv prepared.pc prepared.context np
  have allRun:runFrom mainProgram A tape initial (tp+length)=out:=runFrom_add A tape initial tp length
  have ready:MainReadyToForm out n kd kp:=by
    have hgamma:realValue (out.reals (cacheR 0))=(requestParameters n kd kp).gamma:=by
      rw [heap.2.2.2.2.2.2.2.2 0 (by decide) (by decide)]
      exact prepared.gamma
    have hgrid:realValue (out.reals (cacheR 1))=(requestParameters n kd kp).gridStep:=by
      rw [heap.2.2.2.2.2.2.2.2 1 (by decide) (by decide)]
      exact prepared.grid
    have hpositive:realValue (out.reals (cacheR 2))=magnitudeR (requestParameters n kd kp)^100/4:=by
      rw [heap.2.2.2.2.2.2.2.2 2 (by decide) (by decide)]
      exact prepared.positive
    have hnegative:realValue (out.reals (cacheR 3))=-(magnitudeR (requestParameters n kd kp)^100/4):=by
      rw [heap.2.2.2.2.2.2.2.2 3 (by decide) (by decide)]
      exact prepared.negative
    refine ⟨heap.1,heap.2.1,heap.2.2.1.trans prepared.bits,?_,heap.2.2.2.2.1,
      heap.2.2.2.2.2.1,hgamma,hgrid,hpositive,hnegative,heap.2.2.2.2.2.2.1,
      heap.2.2.2.2.2.2.2.1,?_⟩
    · exact heap.2.2.2.1.trans (congrArg (fun mem=>initialOutputMemory mem 0 n
        (roundBits (requestedPrecision n kd kp) 0) (roundBits (requestedPrecision n kd kp) 1)) prepared.memory)
    · have hs:=runFrom_storageInvariant mainProgram A tape initial (initialStorageInvariant mainProgram n kd kp) (tp+length)
      rwa [allRun] at hs
  have prefixInitial:∀t,t≤tp → ∀r,(runFrom mainProgram A tape initial t).naturals r≤M^(2^48):=by
    intro t ht r
    exact (through t ht r).trans (Nat.pow_le_pow_right
      (by have:=(main_envelope_basic n kd kp hv).1;omega) (by decide))
  refine ⟨tp+length,?_,?_,?_,?_⟩
  · dsimp [mainFormationPreparationCost,length]
    omega
  · rw [allRun]
    exact ready
  · rw [allRun]
    exact bounds.1
  · exact prefix_naturals_append A tape initial s tp length (M^(2^48)) rfl prefixInitial bounds.2

end SchurFormal.MainVM
