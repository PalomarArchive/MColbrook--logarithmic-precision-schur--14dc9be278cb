module
public import Schur.MainGridSteps
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeControl.Compiler NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

theorem grid_start_naturals (s:MachineState mainProgram) (n kd kp M:ℕ)
    (hv:Valid n kd kp) (h:MainScheduleContext s n kd kp)
    (hNat:∀r,s.naturals r≤M) (hwidth:(requestParameters n kd kp).H≤M):
    ∀r,(gridStart s).naturals r≤M:=by
  have hw:=grid_start_width s n kd kp hv h
  have hwValue:s.naturals (cacheTable 80)+s.naturals (cacheN 0)=(requestParameters n kd kp).H:=by
    simpa only [gridStart,Function.update_self] using hw
  intro r
  simp only [gridStart,Function.update_apply]
  split_ifs
  · exact hwValue.le.trans hwidth
  · exact hNat r

theorem main_grid_natural_bounds {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (n kd kp M:ℕ) (hv:Valid n kd kp)
    (hpc:s.pc=mainPC 453) (h:MainScheduleContext s n kd kp)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hpow:2^((requestParameters n kd kp).H)≤M) (hLiteral:fixedNativeLiteralCap mainProgram≤M):
    (∀r,(runFrom mainProgram A tape s (3*(requestParameters n kd kp).H+12)).naturals r≤M) ∧
      ∀t,t≤3*(requestParameters n kd kp).H+12 → ∀r,(runFrom mainProgram A tape s t).naturals r≤M^(2^6):=by
  let width:=(requestParameters n kd kp).H
  let b:=requestedPrecision n kd kp
  have hw:width≤M:=(Nat.lt_two_pow_self (n:=width)).le.trans hpow
  let p:=gridStart s
  have cp:MainScheduleContext p n kd kp:=grid_start_context s n kd kp h
  have ep:=grid_start_step A tape s hpc h.status
  have np:=grid_start_naturals s n kd kp M hv h hNat hw
  have ppc:p.pc=mainEmbedding_2.labels 0:=by
    apply Fin.ext
    change familyLabelStart mainSources 2=familyLabelStart mainSources 2+0
    omega
  have pw:p.naturals (mainEmbedding_2.naturals 3)=width:=grid_start_width s n kd kp hv h
  let q:=runFrom mainProgram A tape p (3*width+5)
  have call:=main_power_call mainEmbedding_2 (fun _ h=>h)
    (by intro i;change 0+i.val=i.val;omega) A tape p width ppc cp.status pw
  have cq:MainScheduleContext q n kd kp:=main_schedule_context_power p q n kd kp cp call.1
  have powerBounds:=main_power_natural_bounds mainEmbedding_2 (fun _ h=>h) A tape p width M
    ppc cp.status pw hM np hpow
  have nq:∀r,q.naturals r≤M:=powerBounds (3*width+5) le_rfl
  have eq:=grid_finish_steps A tape q b width (requestedPrecision_ge_two n kd kp)
    call.2.1 cq.status cq.precision call.2.2
  have he:runFrom mainProgram A tape s (3*width+12)=gridFinish q b width:=by
    rw [show 3*width+12=1+((3*width+5)+6) by omega,runFrom_add,ep,runFrom_add,eq]
  have literal:=fixed_native_literal_bound mainProgram M hLiteral
  have first:∀t,t≤1 → ∀r,(runFrom mainProgram A tape s t).naturals r≤M^(2^6):=by
    intro t ht r
    exact runFrom_prefix_naturals_bound A tape s M 6 hM literal hNat t (by omega) r
  have middle:∀t,t≤3*width+5 → ∀r,(runFrom mainProgram A tape p t).naturals r≤M^(2^6):=by
    intro t ht r
    exact (powerBounds t ht r).trans (Nat.le_self_pow (by decide) M)
  have last:∀t,t≤6 → ∀r,(runFrom mainProgram A tape q t).naturals r≤M^(2^6):=by
    intro t ht r
    exact runFrom_prefix_naturals_bound A tape q M 6 hM literal nq t (by omega) r
  constructor
  · rw [he]
    exact nq
  · rw [show 3*(requestParameters n kd kp).H+12=1+((3*width+5)+6) by dsimp [width];omega]
    exact prefix_naturals_append A tape s p 1 _ _ ep first
      (prefix_naturals_append A tape p q _ 6 _ rfl middle last)

end SchurFormal.MainVM
