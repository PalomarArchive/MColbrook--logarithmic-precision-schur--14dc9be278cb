module
public import Schur.MainFormationRunTotal
public import Schur.MainTraceLocations
public section
namespace SchurFormal.MainProof
open MainVM Operational NativeControl NativeControl.Compiler NativeSchedule NativeSchedule.Circuit
open ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

theorem main_formation_run_all_paths_zero_trace {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState mainProgram) (kd kp:ℕ) (hv:Valid n kd kp)
    (ready:MainReadyToForm s n kd kp)
    (hcap:2*(requestParameters n kd kp).mU*(n*n)≤cap)
    (hNat:∀r,s.naturals r≤mainNativeEnvelope n kd kp):
    ∃steps≤1024*(n+1)^2*((requestParameters n kd kp).mU+(requestParameters n kd kp).J+1)+15,
      MainFormedReturn s (runFrom mainProgram A tape s steps) n kd kp ∧
      (∀r,(runFrom mainProgram A tape s steps).naturals r≤mainNativeEnvelope n kd kp) ∧
      (∀t,t≤steps → ∀r,(runFrom mainProgram A tape s t).naturals r≤mainNativeEnvelope n kd kp^(2^16)) ∧
      traceSum (fun t=>AdaptiveHistory.rangeRequestCharge (mainRangeRequest t)) A tape s steps=0 :=by
  let b:=requestedPrecision n kd kp
  let M:=mainNativeEnvelope n kd kp
  let u:=formationSetup s b
  have eu:runFrom mainProgram A tape s 12=u:=formationSetup_steps A tape s b ready.pc ready.context.status ready.context.precision
  have inputs:MainFormationInputs u n kd kp:=main_formation_setup_inputs s n kd kp hv ready.context
    ready.heap ready.cap ready.gamma ready.logTwo ready.pi
  have setupMetadata:=formation_setup_metadata s b
  have setupCache:=formation_setup_cache_frames s b
  have hM:2≤M:=by have hh:=(main_envelope_basic n kd kp hv).1;change 2≤mainNativeEnvelope n kd kp;omega
  have literal:NativeLiteralBound mainProgram M:=fixed_native_literal_bound mainProgram M (main_envelope_basic n kd kp hv).2.2.1
  have setupBounds:=formation_setup_natural_bounds A tape s b M ready.pc ready.context.status ready.context.precision
    ready.context.zero hM literal hNat
  have ucap:u.usedBits+2*(requestParameters n kd kp).mU*(n*n)≤cap:=by
    rw [setupMetadata.2.1,ready.bits,Nat.zero_add];exact hcap
  obtain ⟨cq,hcq,total,qNat,qPrefix,qAccount⟩:=main_formation_call_accounted A tape u kd kp M hv inputs ucap
    (main_sampler_resources n kd kp hv) setupBounds.1 (main_envelope_heap_capacity n kd kp hv)
  let q:=runFrom mainProgram A tape u cq
  have qbits:q.usedBits≤2*(requestParameters n kd kp).mU*(n*n):=by
    have bound:=total.bits
    rw [setupMetadata.2.1,ready.bits,Nat.zero_add] at bound
    exact bound
  have memory (a:ℕ) (hi:a < BFSHeap.base n .input ∨ BFSHeap.base n .input+2*n*n ≤ a)
      (hg:a < BFSHeap.base n .compact ∨ BFSHeap.base n .compact+2*n*n ≤ a)
      (ht:a < BFSHeap.base n .raw ∨ BFSHeap.base n .raw+2*n*n ≤ a)
      (ho:a < BFSHeap.base n .schur ∨ BFSHeap.base n .schur+2*n*n ≤ a):q.memory a=s.memory a:=
    (total.memory a hi hg ht ho).trans (congrFun setupMetadata.1 a)
  have nc (j:Fin 1024):q.naturals (cacheN j)=s.naturals (cacheN j):=(total.cacheN j).trans (setupCache.1 j)
  have rc (j:Fin 128):q.reals (cacheR j)=s.reals (cacheR j):=(total.cacheR j).trans (setupCache.2 j)
  by_cases normal:q.naturals (mainN 143)=0
  · have finish:=main_formation_normal_steps A tape q total.pc total.context.status total.context.zero normal
    have finalPrefix:=runFrom_prefix_naturals_bound A tape q M 16 hM literal qNat
    have tailBound:=prefix_naturals_append A tape u q cq 2 (M^(2^16)) rfl qPrefix
      (fun t ht r=>finalPrefix t (by omega) r)
    have allBound:=prefix_naturals_append A tape s u 12 (cq+2) (M^(2^16)) eu setupBounds.2 tailBound
    have execution:runFrom mainProgram A tape s (12+(cq+2))=mainFormationNormal q:=by
      rw [runFrom_add,eu,runFrom_add,finish]
    have account:q.usedBits=2*(requestParameters n kd kp).mU*(n*n) ∧ q.naturals (mainN 137)=n*n:=by
      have exactCount:=qAccount normal
      rw [setupMetadata.2.1,ready.bits,Nat.zero_add] at exactCount
      exact exactCount
    have stored:=runFrom_storageInvariant mainProgram A tape s ready.storage (12+(cq+2))
    rw [execution] at stored
    refine ⟨12+(cq+2),by omega,?_,?_,allBound,?_⟩
    · rw [execution]
      exact ⟨total.context.precision,qbits,stored,nc,rc,memory,Or.inl ⟨rfl,
        main_schedule_context_pc q (mainPC 621) n kd kp total.context,account.1,normal,account.2⟩⟩
    · rw [execution];exact qNat
    · apply main_trace_zero_before_endpoint A tape s (12+(cq+2))
      rw [execution]
      change ¬AfterRangeLabel (mainPC 621)
      exact main_control_before_range 621 (by decide)
  · have finish:=main_formation_exception_steps A tape q total.pc total.context.status total.context.zero normal
    have finalPrefix:=runFrom_prefix_naturals_bound A tape q M 16 hM literal qNat
    have tailBound:=prefix_naturals_append A tape u q cq 3 (M^(2^16)) rfl qPrefix
      (fun t ht r=>finalPrefix t (by omega) r)
    have allBound:=prefix_naturals_append A tape s u 12 (cq+3) (M^(2^16)) eu setupBounds.2 tailBound
    have execution:runFrom mainProgram A tape s (12+(cq+3))=mainFormationException q:=by
      rw [runFrom_add,eu,runFrom_add,finish]
    have stored:=runFrom_storageInvariant mainProgram A tape s ready.storage (12+(cq+3))
    rw [execution] at stored
    refine ⟨12+(cq+3),by omega,?_,?_,allBound,?_⟩
    · rw [execution]
      exact ⟨total.context.precision,qbits,stored,nc,rc,memory,Or.inr ⟨rfl,rfl⟩⟩
    · rw [execution];exact qNat
    · have prefixExecution : runFrom mainProgram A tape s (12+cq)=q := by
        rw [runFrom_add,eu]
      have prefixZero : traceSum (fun t=>AdaptiveHistory.rangeRequestCharge (mainRangeRequest t))
          A tape s (12+cq)=0 := by
        apply main_trace_zero_before_endpoint
        rw [prefixExecution,total.pc]
        exact main_block_before_range 6 (by decide) 900
      have tailZero:=main_formation_finish_trace_zero A tape q total.pc total.context.status
      calc
        traceSum (fun t=>AdaptiveHistory.rangeRequestCharge (mainRangeRequest t))
            A tape s (12+(cq+3)) =
          traceSum (fun t=>AdaptiveHistory.rangeRequestCharge (mainRangeRequest t)) A tape s (12+cq)+
            traceSum (fun t=>AdaptiveHistory.rangeRequestCharge (mainRangeRequest t)) A tape q 3 := by
              rw [show 12+(cq+3)=(12+cq)+3 by omega,traceSum_add,prefixExecution]
        _=0 := by rw [prefixZero,tailZero]

end SchurFormal.MainProof
