module
public import Schur.MainThresholdSteps
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeControl.Compiler NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

theorem threshold_start_naturals (s:MachineState mainProgram) (n kd kp M:ℕ)
    (hv:Valid n kd kp) (h:MainScheduleContext s n kd kp)
    (hNat:∀r,s.naturals r≤M) (hwidth:thresholdExponent n kd kp≤M) (h100:100≤M):
    ∀r,(thresholdStart s).naturals r≤M:=by
  have hw:=threshold_start_width s n kd kp h
  have hwValue:s.naturals (cacheTable 440)*100-s.naturals (cacheN 2)=thresholdExponent n kd kp:=by
    simpa only [thresholdStart,Function.update_self] using hw
  intro r
  simp only [thresholdStart,Function.update_apply]
  split_ifs
  · exact hwValue.le.trans hwidth
  · exact h100
  · exact hNat r

theorem main_threshold_natural_bounds {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (n kd kp M:ℕ) (hv:Valid n kd kp)
    (hpc:s.pc=mainPC 461) (h:MainScheduleContext s n kd kp)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (h100:100≤M) (hpow:2^(thresholdExponent n kd kp)≤M) (hLiteral:fixedNativeLiteralCap mainProgram≤M):
    (∀r,(runFrom mainProgram A tape s (3*thresholdExponent n kd kp+12)).naturals r≤M) ∧
      ∀t,t≤3*thresholdExponent n kd kp+12 → ∀r,(runFrom mainProgram A tape s t).naturals r≤M^(2^8):=by
  let width:=thresholdExponent n kd kp
  let b:=requestedPrecision n kd kp
  have hw:width≤M:=(Nat.lt_two_pow_self (n:=width)).le.trans hpow
  let p:=thresholdStart s
  have cp:MainScheduleContext p n kd kp:=threshold_start_context s n kd kp h
  have ep:=threshold_start_steps A tape s hpc h.status
  have np:=threshold_start_naturals s n kd kp M hv h hNat hw h100
  have ppc:p.pc=mainEmbedding_3.labels 0:=by
    apply Fin.ext
    change familyLabelStart mainSources 3=familyLabelStart mainSources 3+0
    omega
  have pw:p.naturals (mainEmbedding_3.naturals 3)=width:=threshold_start_width s n kd kp h
  let q:=runFrom mainProgram A tape p (3*width+5)
  have call:=main_power_call mainEmbedding_3 (fun _ h=>h)
    (by intro i;change 0+i.val=i.val;omega) A tape p width ppc cp.status pw
  have cq:MainScheduleContext q n kd kp:=main_schedule_context_power p q n kd kp cp call.1
  have powerBounds:=main_power_natural_bounds mainEmbedding_3 (fun _ h=>h) A tape p width M
    ppc cp.status pw hM np hpow
  have nq:∀r,q.naturals r≤M:=powerBounds (3*width+5) le_rfl
  have eq:=threshold_finish_steps A tape q b width
    call.2.1 cq.status cq.precision call.2.2
  have he:runFrom mainProgram A tape s (3*width+12)=thresholdFinish q b width:=by
    rw [show 3*width+12=3+((3*width+5)+4) by omega,runFrom_add,ep,runFrom_add,eq]
  have literal:=fixed_native_literal_bound mainProgram M hLiteral
  have first:∀t,t≤3 → ∀r,(runFrom mainProgram A tape s t).naturals r≤M^(2^8):=by
    intro t ht r
    exact runFrom_prefix_naturals_bound A tape s M 8 hM literal hNat t (by omega) r
  have middle:∀t,t≤3*width+5 → ∀r,(runFrom mainProgram A tape p t).naturals r≤M^(2^8):=by
    intro t ht r
    exact (powerBounds t ht r).trans (Nat.le_self_pow (by decide) M)
  have last:∀t,t≤4 → ∀r,(runFrom mainProgram A tape q t).naturals r≤M^(2^8):=by
    intro t ht r
    exact runFrom_prefix_naturals_bound A tape q M 8 hM literal nq t (by omega) r
  constructor
  · rw [he]
    exact nq
  · rw [show 3*thresholdExponent n kd kp+12=3+((3*width+5)+4) by dsimp [width];omega]
    exact prefix_naturals_append A tape s p 3 _ _ ep first
      (prefix_naturals_append A tape p q _ 4 _ rfl middle last)

end SchurFormal.MainVM
