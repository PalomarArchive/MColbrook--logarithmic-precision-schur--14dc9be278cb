module
public import Schur.MainParameterExecution
public import Schur.NativeScheduleCircuitGrowth
public import Schur.NativeSubroutineBounds
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeControl.Compiler NativeSchedule.Circuit ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

theorem parameterNaturalBound_initial (n kd kp:ℕ):
    parameterInitialBound n kd kp≤parameterNaturalBound n kd kp:=
  parameterBudget.lower (initialTable n kd kp) (parameterInitialBound n kd kp)

theorem main_initial_naturals_bound (n kd kp M:ℕ) (hM:parameterNaturalBound n kd kp≤M):
    ∀r,(SchurFormal.initialState mainProgram n kd kp).naturals r≤M:=by
  have h0:=parameterNaturalBound_initial n kd kp
  intro r
  simp only [SchurFormal.initialState]
  split_ifs <;> unfold parameterInitialBound at h0 <;> omega

theorem main_parameter_prefix_naturals {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (n kd kp steps M:ℕ) (hv:Valid n kd kp) (hM:parameterNaturalBound n kd kp≤M)
    (hFinish:(runFrom parameterEvaluator.program A tape
      (SchurFormal.initialState parameterEvaluator.program n kd kp) steps).status=.running):
    ∀t,t≤1+steps → ∀r,
      (runFrom mainProgram A tape (SchurFormal.initialState mainProgram n kd kp) t).naturals r≤M:=by
  let s:=parameterCallerStart n kd kp
  have p0:projectState mainEmbedding_0.toRegisterEmbedding 0 s=
      SchurFormal.initialState parameterEvaluator.program n kd kp:=parameter_initial_projection n kd kp
  have hs:s.pc=mainEmbedding_0.labels 0:=by
    apply Fin.ext
    change familyLabelStart mainSources 0=familyLabelStart mainSources 0+0
    omega
  have ns:∀r,s.naturals r≤M:=main_initial_naturals_bound n kd kp M hM
  have hSource:(runFrom (mainSources 0) A tape (projectState mainEmbedding_0.toRegisterEmbedding 0 s) steps).status=.running:=by
    rw [p0]
    exact hFinish
  have hp:∀t,t≤steps → ∀r,(runFrom mainProgram A tape s t).naturals r≤M:=by
    apply subroutine_prefix_naturals_bound mainEmbedding_0 parameterEvaluator.returnPC 0
      parameterEvaluator.returnCode (fun _ h=>h) A tape s steps M hs hSource ns
    intro t ht r
    change (runFrom parameterEvaluator.program A tape (projectState mainEmbedding_0.toRegisterEmbedding 0 s) t).naturals r≤M
    rw [p0]
    exact (parameter_initial_state_naturals_bound n kd kp hv A tape t r).trans hM
  intro t ht r
  by_cases h0:t=0
  · subst t
    exact main_initial_naturals_bound n kd kp M hM r
  · have he:runFrom mainProgram A tape (SchurFormal.initialState mainProgram n kd kp) 1=s:=
      main_entry_step A tape _ rfl rfl
    rw [show t=1+(t-1) by omega,runFrom_add,he]
    exact hp (t-1) (by omega) r

end SchurFormal.MainVM
