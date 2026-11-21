module
public import Schur.MainPreparation
public import Schur.MainGammaKernel
public import Schur.MainGammaBounds
public import Schur.MainGridKernel
public import Schur.MainGridBounds
public import Schur.MainThresholdKernel
public import Schur.MainThresholdBounds
public import Schur.MainNativeEnvelope
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3500000

structure MainScalarsPrepared (s:MachineState mainProgram) (n kd kp:ℕ):Prop where
  context:MainScheduleContext s n kd kp
  pc:s.pc=mainPC 467
  bits:s.usedBits=0
  memory:s.memory=(fun _=>floatZero)
  gamma:realValue (s.reals (cacheR 0))=(requestParameters n kd kp).gamma
  grid:realValue (s.reals (cacheR 1))=(requestParameters n kd kp).gridStep
  positive:realValue (s.reals (cacheR 2))=magnitudeR (requestParameters n kd kp)^100/4
  negative:realValue (s.reals (cacheR 3))=-(magnitudeR (requestParameters n kd kp)^100/4)

theorem main_scalar_preparation_entry {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (n kd kp:ℕ) (hv:Valid n kd kp):
    ∃steps,steps≤parameterPlan.cost (initialTable n kd kp)+449+
        (3*gammaExponent n kd kp+10)+(3*(requestParameters n kd kp).H+12)+
        (3*thresholdExponent n kd kp+12) ∧
      MainScalarsPrepared (runFrom mainProgram A tape (SchurFormal.initialState mainProgram n kd kp) steps) n kd kp ∧
      (∀r,(runFrom mainProgram A tape (SchurFormal.initialState mainProgram n kd kp) steps).naturals r≤mainNativeEnvelope n kd kp) ∧
      ∀t,t≤steps → ∀r,(runFrom mainProgram A tape (SchurFormal.initialState mainProgram n kd kp) t).naturals r≤
        mainNativeEnvelope n kd kp^(2^8):=by
  let M:=mainNativeEnvelope n kd kp
  have basic:=main_envelope_basic n kd kp hv
  have powers:=main_envelope_power_two n kd kp hv
  have hM:2^30≤M:=basic.1
  obtain ⟨tp,htp,prepared,np,prefixP⟩:=main_preparation_entry A tape n kd kp M hv
    (by omega) basic.2.1 basic.2.2.1
  let initial:=SchurFormal.initialState mainProgram n kd kp
  let p:=runFrom mainProgram A tape initial tp
  let cg:=3*gammaExponent n kd kp+10
  let ch:=3*(requestParameters n kd kp).H+12
  let ct:=3*thresholdExponent n kd kp+12
  let g:=runFrom mainProgram A tape p cg
  have gamma:=main_gamma_entry A tape p n kd kp hv prepared.pc
    (main_prepared_context p n kd kp prepared)
  have gammaBounds:=main_gamma_natural_bounds A tape p n kd kp M hv prepared.pc
    (main_prepared_context p n kd kp prepared) (by omega) np powers.1 basic.2.2.1
  let q:=runFrom mainProgram A tape g ch
  have grid:=main_grid_entry A tape g n kd kp hv gamma.2.1 gamma.1
  have gridBounds:=main_grid_natural_bounds A tape g n kd kp M hv gamma.2.1 gamma.1
    (by omega) gammaBounds.1 powers.2.1 basic.2.2.1
  let out:=runFrom mainProgram A tape q ct
  have threshold:=main_threshold_entry A tape q n kd kp hv grid.2.1 grid.1
  have thresholdBounds:=main_threshold_natural_bounds A tape q n kd kp M hv grid.2.1 grid.1
    (by omega) gridBounds.1 (by omega) powers.2.2.2 basic.2.2.1
  have allRun:runFrom mainProgram A tape initial (tp+(cg+(ch+ct)))=out:=by
    rw [runFrom_add,runFrom_add,runFrom_add]
  have proof:MainScalarsPrepared out n kd kp:=by
    refine ⟨threshold.1,threshold.2.1,?_,?_,?_,?_,threshold.2.2.1,threshold.2.2.2.1⟩
    · exact threshold.2.2.2.2.2.1.trans (grid.2.2.2.2.1.trans (gamma.2.2.2.2.1.trans prepared.bits))
    · exact threshold.2.2.2.2.1.trans (grid.2.2.2.1.trans (gamma.2.2.2.1.trans prepared.memory))
    · rw [threshold.2.2.2.2.2.2 0 ⟨by decide,by decide⟩,grid.2.2.2.2.2 0 (by decide)]
      exact gamma.2.2.1
    · rw [threshold.2.2.2.2.2.2 1 ⟨by decide,by decide⟩]
      exact grid.2.2.1
  have lift5:∀x:ℕ,x≤M^(2^5) → x≤M^(2^8):=by
    intro x hx
    exact hx.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have lift6:∀x:ℕ,x≤M^(2^6) → x≤M^(2^8):=by
    intro x hx
    exact hx.trans (Nat.pow_le_pow_right (by omega) (by decide))
  have allPrefix:=prefix_naturals_append A tape initial p tp (cg+(ch+ct)) (M^(2^8)) rfl
    (fun t ht r=>lift5 _ (prefixP t ht r))
    (prefix_naturals_append A tape p g cg (ch+ct) (M^(2^8)) rfl
      (fun t ht r=>lift5 _ (gammaBounds.2 t ht r))
      (prefix_naturals_append A tape g q ch ct (M^(2^8)) rfl
        (fun t ht r=>lift6 _ (gridBounds.2 t ht r)) thresholdBounds.2))
  refine ⟨tp+(cg+(ch+ct)),by dsimp [cg,ch,ct];omega,?_,?_,allPrefix⟩
  · rw [allRun]
    exact proof
  · rw [allRun]
    exact thresholdBounds.1

end SchurFormal.MainVM
