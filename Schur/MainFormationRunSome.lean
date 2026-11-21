module
public import Schur.MainFormationRunTotal
public import Schur.MainFormationRunSomeCall
public section
namespace SchurFormal.MainVM
open Operational MultiplyVM NativeControl NativeControl.Compiler NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem main_formation_run_some {n cap:ℕ}
    (A Ghat:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState mainProgram) (kd kp nextBit:ℕ) (hv:Valid n kd kp)
    (ready:MainReadyToForm s n kd kp)
    (hvalue:samplerMatrixAt tape 0 0 (n^3) (requestedPrecision n kd kp)
      (requestParameters n kd kp).J (requestParameters n kd kp).ell
      (requestParameters n kd kp).mU n n=some (Ghat,nextBit,n*n))
    (hcap:nextBit≤cap) (hNat:∀r,s.naturals r≤mainNativeEnvelope n kd kp):
    ∃steps≤1024*(n+1)^2*((requestParameters n kd kp).mU+(requestParameters n kd kp).J+1)+15,
      let t:=runFrom mainProgram A tape s steps
      MainFormedReturn s t n kd kp ∧ t.pc=mainPC 621 ∧
      (∀i j:Fin n,memoryComplex t.memory (BFSHeap.base n .schur) n i.val j.val=
        formationInput (requestedPrecision n kd kp) (requestParameters n kd kp).gamma A Ghat i j) ∧
      (∀r,t.naturals r≤mainNativeEnvelope n kd kp) ∧
      (∀u,u≤steps → ∀r,(runFrom mainProgram A tape s u).naturals r≤mainNativeEnvelope n kd kp^(2^16)) := by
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
  have sampleValue:samplerMatrixAt tape u.usedBits 0 (n^3) b (requestParameters n kd kp).J
      (requestParameters n kd kp).ell (requestParameters n kd kp).mU n n=some (Ghat,nextBit,n*n):=by
    rw [setupMetadata.2.1,ready.bits]
    exact hvalue
  have us:StorageInvariant u:=by
    have st:=runFrom_storageInvariant mainProgram A tape s ready.storage 12
    rwa [eu] at st
  obtain ⟨cq,hcq,ctx,qpc,qbits,qflag,qentries,qvalue,qs,qnc,qrc,qmem,qNat,qPrefix⟩:=main_formation_call_some_framed
    A Ghat tape u kd kp nextBit hv inputs us sampleValue hcap M (main_sampler_resources n kd kp hv)
      setupBounds.1 (main_envelope_heap_capacity n kd kp hv)
  let q:=runFrom mainProgram A tape u cq
  have info:=(samplerMatrixAt_some_iff tape 0 0 (n^3) b (requestParameters n kd kp).J
    (requestParameters n kd kp).ell (requestParameters n kd kp).mU n n Ghat nextBit (n*n)).mp hvalue
  have packet:nextBit=2*(requestParameters n kd kp).mU*(n*n):=by
    simpa only [Nat.zero_add] using info.2.1
  have exactBits:q.usedBits=2*(requestParameters n kd kp).mU*(n*n):=qbits.trans packet
  have finish:=main_formation_normal_steps A tape q qpc ctx.status ctx.zero qflag
  have finalPrefix:=runFrom_prefix_naturals_bound A tape q M 16 hM literal qNat
  have tailBound:=prefix_naturals_append A tape u q cq 2 (M^(2^16)) rfl qPrefix
    (fun t ht r=>finalPrefix t (by omega) r)
  have allBound:=prefix_naturals_append A tape s u 12 (cq+2) (M^(2^16)) eu setupBounds.2 tailBound
  have execution:runFrom mainProgram A tape s (12+(cq+2))=mainFormationNormal q:=by
    rw [Operational.runFrom_add,eu,Operational.runFrom_add,finish]
  refine ⟨12+(cq+2),by omega,?_⟩
  rw [execution]
  refine ⟨⟨ctx.precision,exactBits.le,qs,?_,?_,?_,Or.inl ⟨rfl,
    main_schedule_context_pc q (mainPC 621) n kd kp ctx,exactBits,qflag,qentries⟩⟩,rfl,qvalue,qNat,allBound⟩
  · intro j;exact (qnc j).trans (setupCache.1 j)
  · intro j;exact (qrc j).trans (setupCache.2 j)
  · intro a hi hg ht ho
    exact (qmem a hi hg ht ho).trans (congrFun setupMetadata.1 a)

end SchurFormal.MainVM
