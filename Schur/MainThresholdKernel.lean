module
public import Schur.MainThresholdSteps
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

theorem threshold_finish_other_cache (s:MachineState mainProgram) (b width:ℕ)
    (j:Fin 128) (hj:j≠2 ∧ j≠3):
    (thresholdFinish s b width).reals (cacheR j)=s.reals (cacheR j):=by
  have h0:cacheR j≠mainR 0:=cacheR_ne_mainR j 0
  have h1:cacheR j≠mainR 1:=cacheR_ne_mainR j 1
  have h2:cacheR j≠mainR 2:=cacheR_ne_mainR j 2
  simp [thresholdFinish,cacheR_injective.eq_iff,hj.1,hj.2,h0,h1,h2]

theorem main_threshold_entry {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (n kd kp:ℕ) (hv:Valid n kd kp)
    (hpc:s.pc=mainPC 461) (h:MainScheduleContext s n kd kp):
    let out:=runFrom mainProgram A tape s (3*thresholdExponent n kd kp+12)
    MainScheduleContext out n kd kp ∧ out.pc=mainPC 467 ∧
      realValue (out.reals (cacheR 2))=magnitudeR (requestParameters n kd kp)^100/4 ∧
      realValue (out.reals (cacheR 3))=-(magnitudeR (requestParameters n kd kp)^100/4) ∧
      out.memory=s.memory ∧ out.usedBits=s.usedBits ∧
      ∀j:Fin 128,j≠2 ∧ j≠3 → out.reals (cacheR j)=s.reals (cacheR j):=by
  let width:=thresholdExponent n kd kp
  let b:=requestedPrecision n kd kp
  let p:=thresholdStart s
  have cp:MainScheduleContext p n kd kp:=threshold_start_context s n kd kp h
  have ep:=threshold_start_steps A tape s hpc h.status
  have ppc:p.pc=mainEmbedding_3.labels 0:=by
    apply Fin.ext
    change familyLabelStart mainSources 3=familyLabelStart mainSources 3+0
    omega
  have hw:p.naturals (mainEmbedding_3.naturals 3)=width:=threshold_start_width s n kd kp h
  let q:=runFrom mainProgram A tape p (3*width+5)
  have call:=main_power_call mainEmbedding_3 (fun _ h=>h)
    (by intro i;change 0+i.val=i.val;omega) A tape p width ppc cp.status hw
  have cq:MainScheduleContext q n kd kp:=main_schedule_context_power p q n kd kp cp call.1
  have qpow:q.naturals (mainN 5)=2^width:=call.2.2
  have eq:=threshold_finish_steps A tape q b width
    call.2.1 cq.status cq.precision qpow
  have he:runFrom mainProgram A tape s (3*width+12)=thresholdFinish q b width:=by
    rw [show 3*width+12=3+((3*width+5)+4) by omega,runFrom_add,ep,runFrom_add,eq]
  change let out:=runFrom mainProgram A tape s (3*width+12); _
  rw [he]
  refine ⟨threshold_finish_context q b width n kd kp cq,rfl,?_,?_,call.1.memory,call.1.bits,?_⟩
  · rw [threshold_finish_positive q b width (requestedPrecision_ge_two n kd kp)]
    exact (requested_threshold_power n kd kp hv).symm
  · rw [threshold_finish_negative q b width (requestedPrecision_ge_two n kd kp)]
    congr 1
    exact (requested_threshold_power n kd kp hv).symm
  · intro j hj
    rw [threshold_finish_other_cache q b width j hj,call.1.reals]
    rfl

end SchurFormal.MainVM
