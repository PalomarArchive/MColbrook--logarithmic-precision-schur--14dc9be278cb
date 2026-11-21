module
public import Schur.MainPrecisionSelection
public import Schur.MainParameterBounds
public import Schur.ScalarExecutionFrame
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeControl.Compiler NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

structure MainPrepared (s:MachineState mainProgram) (n kd kp:ℕ):Prop where
  pc:s.pc=mainPC 448
  status:s.status=.running
  precision:s.precision=some (requestedPrecision n kd kp)
  bits:s.usedBits=0
  reals:∀r,s.reals r=floatZero
  memory:s.memory=(fun _=>floatZero)
  table:∀i:Fin 441,s.naturals (cacheTable i)=eval (inputData n kd kp) (table i.val)
  zero:s.naturals (cacheN 0)=0
  one:s.naturals (cacheN 1)=1
  two:s.naturals (cacheN 2)=2
  four:s.naturals (cacheN 3)=4
  eight:s.naturals (cacheN 4)=8

theorem main_preparation_entry {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (n kd kp M:ℕ) (hv:Valid n kd kp)
    (hM:8≤M) (hParameter:parameterNaturalBound n kd kp≤M)
    (hLiteral:fixedNativeLiteralCap mainProgram≤M):
    ∃steps,steps≤parameterPlan.cost (initialTable n kd kp)+449 ∧
      MainPrepared (runFrom mainProgram A tape (SchurFormal.initialState mainProgram n kd kp) steps) n kd kp ∧
      (∀r,(runFrom mainProgram A tape (SchurFormal.initialState mainProgram n kd kp) steps).naturals r≤M) ∧
      ∀t,t≤steps → ∀r,(runFrom mainProgram A tape (SchurFormal.initialState mainProgram n kd kp) t).naturals r≤M^(2^5):=by
  let initial:=SchurFormal.initialState mainProgram n kd kp
  obtain ⟨tp,htp,pcP,statusP,precisionP,bitsP,realsP,memoryP,tableP,sourceSteps,htSource,sourceStatus⟩:=
    main_parameter_entry_certificate A tape n kd kp hv
  let p:=runFrom mainProgram A tape initial tp
  have ppc:p.pc=(mainBlock 0).labels (mainBlock 0).returnLabel:=pcP
  have ps:p.status=.running:=statusP
  have np:∀r,p.naturals r≤M:=by
    have hPrefix:=main_parameter_prefix_naturals A tape n kd kp sourceSteps M hv hParameter sourceStatus
    rw [←htSource] at hPrefix
    exact hPrefix tp le_rfl
  have prefixP:∀t,t≤tp → ∀r,(runFrom mainProgram A tape initial t).naturals r≤M^(2^5):=by
    intro t ht r
    have hPrefix:=main_parameter_prefix_naturals A tape n kd kp sourceSteps M hv hParameter sourceStatus
    rw [←htSource] at hPrefix
    exact (hPrefix t ht r).trans (Nat.le_self_pow (by decide) M)
  let q:MachineState mainProgram:={p with pc:=mainPC 1}
  have pcode:mainProgram.code p.pc=.jump (mainPC 1):=by
    rw [ppc,main_return_code_0]
    rfl
  have ep:runFrom mainProgram A tape p 1=q:=by
    apply main_state_ext
    all_goals simp [runFrom,transition,ps,pcode,q]
  have nq:∀r,q.naturals r≤M:=np
  have ready:=main_cache_then_precision A tape q n kd kp hv rfl statusP precisionP tableP
  obtain ⟨pc,status,precision,memory,bits,reals,values,zero,header⟩:=ready
  have prepared:MainPrepared (runFrom mainProgram A tape q 447) n kd kp:=by
    have control:=main_cache_prepare_controls q
    refine ⟨pc,status,precision,bits.trans bitsP,?_,memory.trans memoryP,values,zero,?_,?_,?_,?_⟩
    · intro r
      rw [reals]
      exact realsP r
    · exact (header (1:Fin 16)).trans control.2.1
    · exact (header (2:Fin 16)).trans control.2.2.1
    · exact (header (3:Fin 16)).trans control.2.2.2.1
    · exact (header (4:Fin 16)).trans control.2.2.2.2
  let g:=mainCachePrepare q
  have eq:runFrom mainProgram A tape q 5=g:=main_cache_prepare_steps A tape q rfl statusP
  have ng:=main_cache_prepare_naturals q M hM nq
  have cg:=main_cache_prepare_controls q
  let h:=runFrom mainProgram A tape g 441
  have cache:=main_cache_entry A tape g rfl statusP cg.1
  have hpc:h.pc=mainPC 447:=cache.1
  have nh:∀r,h.naturals r≤M:=main_cache_natural_bounds A tape g M rfl statusP cg.1 ng 441 le_rfl
  let out:=runFrom mainProgram A tape h 1
  have outN:∀r,out.naturals r≤M:=by
    intro r
    have frame:(runFrom mainProgram A tape h 1).naturals r=h.naturals r:=by
      apply runFrom_natural_frame
      intro j hj
      have hj0:j=0:=by omega
      subst j
      simp [runFrom,hpc,main_code_447,writesNatural]
    rw [frame]
    exact nh r
  have eqOut:runFrom mainProgram A tape q 447=out:=by
    rw [show 447=5+(441+1) by decide,runFrom_add,eq,runFrom_add]
  have allRun:runFrom mainProgram A tape initial (tp+(1+447))=out:=by
    rw [runFrom_add,runFrom_add,ep,eqOut]
  have literal:NativeLiteralBound mainProgram M:=fixed_native_literal_bound mainProgram M hLiteral
  have prefixReturn:∀t,t≤1 → ∀r,(runFrom mainProgram A tape p t).naturals r≤M^(2^5):=by
    intro t ht r
    exact runFrom_prefix_naturals_bound A tape p M 5 (by omega) literal np t (by omega) r
  have prefixPrepare:∀t,t≤5 → ∀r,(runFrom mainProgram A tape q t).naturals r≤M^(2^5):=by
    intro t ht r
    exact runFrom_prefix_naturals_bound A tape q M 5 (by omega) literal nq t ht r
  have prefixCache:∀t,t≤441 → ∀r,(runFrom mainProgram A tape g t).naturals r≤M^(2^5):=by
    intro t ht r
    exact (main_cache_natural_bounds A tape g M rfl statusP cg.1 ng t ht r).trans (Nat.le_self_pow (by decide) M)
  have prefixSelect:∀t,t≤1 → ∀r,(runFrom mainProgram A tape h t).naturals r≤M^(2^5):=by
    intro t ht r
    exact runFrom_prefix_naturals_bound A tape h M 5 (by omega) literal nh t (by omega) r
  have prefixQ:=prefix_naturals_append A tape q g 5 (441+1) (M^(2^5)) eq prefixPrepare
    (prefix_naturals_append A tape g h 441 1 (M^(2^5)) rfl prefixCache prefixSelect)
  have prefixTail:=prefix_naturals_append A tape p q 1 447 (M^(2^5)) ep prefixReturn
    (by simpa only [show 5+(441+1)=447 by decide] using prefixQ)
  refine ⟨tp+(1+447),by omega,?_,?_,?_⟩
  · rw [allRun,←eqOut]
    exact prepared
  · rw [allRun]
    exact outN
  · exact prefix_naturals_append A tape initial p tp (1+447) (M^(2^5)) rfl prefixP prefixTail

end SchurFormal.MainVM
