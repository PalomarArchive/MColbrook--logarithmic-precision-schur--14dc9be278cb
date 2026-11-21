module
public import Schur.MainGammaSteps
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

theorem gamma_finish_other_cache (s:MachineState mainProgram) (b width:ℕ)
    (j:Fin 128) (hj:j≠0):
    (gammaFinish s b width).reals (cacheR j)=s.reals (cacheR j):=by
  have h0:cacheR j≠mainR 0:=cacheR_ne_mainR j 0
  have h1:cacheR j≠mainR 1:=cacheR_ne_mainR j 1
  simp [gammaFinish,Function.update_apply,cacheR_injective.eq_iff,hj,h0,h1]

theorem main_gamma_entry {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (n kd kp:ℕ) (hv:Valid n kd kp)
    (hpc:s.pc=mainPC 448) (h:MainScheduleContext s n kd kp):
    let out:=runFrom mainProgram A tape s (3*gammaExponent n kd kp+10)
    MainScheduleContext out n kd kp ∧ out.pc=mainPC 453 ∧
      realValue (out.reals (cacheR 0))=(requestParameters n kd kp).gamma ∧
      out.memory=s.memory ∧ out.usedBits=s.usedBits ∧
      ∀j:Fin 128,j≠0 → out.reals (cacheR j)=s.reals (cacheR j):=by
  let width:=gammaExponent n kd kp
  let b:=requestedPrecision n kd kp
  let p:=gammaStart s
  have cp:MainScheduleContext p n kd kp:=gamma_start_context s n kd kp h
  have ep:=gamma_start_step A tape s hpc h.status
  have ppc:p.pc=mainEmbedding_1.labels 0:=by
    apply Fin.ext
    change familyLabelStart mainSources 1=familyLabelStart mainSources 1+0
    omega
  have hw:p.naturals (mainEmbedding_1.naturals 3)=width:=gamma_start_width s n kd kp hv h
  let q:=runFrom mainProgram A tape p (3*width+5)
  have call:=main_power_call mainEmbedding_1 (fun _ h=>h)
    (by intro i;change 0+i.val=i.val;omega) A tape p width ppc cp.status hw
  have cq:MainScheduleContext q n kd kp:=main_schedule_context_power p q n kd kp cp call.1
  have qp:q.pc=mainEmbedding_1.labels 7:=call.2.1
  have qpow:q.naturals (mainN 5)=2^width:=call.2.2
  have eq:=gamma_finish_steps A tape q b width (requestedPrecision_ge_two n kd kp)
    qp cq.status cq.precision qpow
  have he:runFrom mainProgram A tape s (3*width+10)=gammaFinish q b width:=by
    rw [show 3*width+10=1+((3*width+5)+4) by omega,runFrom_add,ep,runFrom_add,eq]
  change let out:=runFrom mainProgram A tape s (3*width+10); _
  rw [he]
  refine ⟨gamma_finish_context q b width n kd kp cq,rfl,?_,call.1.memory,call.1.bits,?_⟩
  · rw [gamma_finish_value q b width (requestedPrecision_ge_two n kd kp)]
    exact (requested_gamma_reciprocal n kd kp hv).symm
  · intro j hj
    rw [gamma_finish_other_cache q b width j hj,call.1.reals]
    rfl

end SchurFormal.MainVM
