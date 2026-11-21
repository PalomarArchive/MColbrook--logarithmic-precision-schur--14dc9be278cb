module
public import Schur.MainHeapPreparation
public import Schur.MainElementaryLiteralBounds
public import Schur.MainHeapEnvelope
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeControl.Compiler NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

theorem main_heap_preparation_natural_bounds {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (n kd kp:ℕ) (hv:Valid n kd kp)
    (hpc:s.pc=mainPC 467) (h:MainScheduleContext s n kd kp)
    (hNat:∀r,s.naturals r≤mainNativeEnvelope n kd kp):
    let cost:=33*(requestParameters n kd kp).J+16*n^2+5*n+132
    (∀r,(runFrom mainProgram A tape s cost).naturals r≤mainNativeEnvelope n kd kp) ∧
      ∀t,t≤cost → ∀r,(runFrom mainProgram A tape s t).naturals r≤mainNativeEnvelope n kd kp^(2^48):=by
  let M:=mainNativeEnvelope n kd kp
  let p:=requestParameters n kd kp
  let b:=requestedPrecision n kd kp
  have basic:=main_envelope_basic n kd kp hv
  have hM:2^30≤M:=basic.1
  have literal:=fixed_native_literal_bound mainProgram M basic.2.2.1
  have elementary:=main_elementary_literal_bounds M literal
  have numerical:=requested_vm_hypotheses n kd kp 1 b hv (by decide) hv.1 le_rfl
  have hHeap:BFSHeap.capacity n+1≤M:=main_envelope_heap_capacity n kd kp hv
  have hregion:16*BFSHeap.stride n≤M:=by dsimp [BFSHeap.capacity] at hHeap;omega
  have hcap:n^3≤M:=by have:=main_envelope_entry_cap n kd kp hv;omega
  have hseries:2*p.J+2≤M:=by
    have hh:=main_envelope_series_budget n kd kp hv
    change (2*p.J+4)^2≤M at hh
    nlinarith
  let start:=constantPrepStart s
  have cs:MainScheduleContext start n kd kp:=constant_prep_start_context s n kd kp h
  have enter:=constant_prep_start_step A tape s hpc h.status
  have ep:start.pc=mainEmbedding_4.labels 0:=by
    apply Fin.ext
    change familyLabelStart mainSources 4=familyLabelStart mainSources 4+0
    omega
  have terms:start.naturals (mainN 21)=p.J:=by
    change s.naturals (cacheTable 190)+s.naturals (cacheN 0)=p.J
    rw [h.zero,Nat.add_zero,h.values]
    exact scheduleValue_series n kd kp hv
  have nStart:∀r,start.naturals r≤M:=by
    have hvalue:s.naturals (cacheTable 190)+s.naturals (cacheN 0)≤M:=by
      rw [h.zero,Nat.add_zero]
      exact hNat _
    intro r
    change Function.update s.naturals (mainN 21) _ r≤M
    by_cases hr:r=mainN 21
    · simpa [hr] using hvalue
    · simpa [hr] using hNat r
  let q:=runFrom mainProgram A tape start (33*p.J+61)
  have prep:=main_constant_prep_call A tape start b p.J numerical.precision numerical.series
    ep cs.status cs.precision terms numerical.scaled
  have prepBound:=main_constant_prep_natural_bounds A tape start b p.J M numerical.precision numerical.series
    ep cs.status cs.precision terms numerical.scaled (by omega) nStart hseries literal elementary.2.1 elementary.2.2
  have cq:MainScheduleContext q n kd kp:=main_schedule_context_cached start q n kd kp cs prep.1
  let r:MachineState mainProgram:={q with pc:=mainPC 470}
  have qr:runFrom mainProgram A tape q 1=r:=by
    have qpc:q.pc=mainEmbedding_4.labels 410:=prep.2.1
    have code:mainProgram.code q.pc=.jump (mainPC 470):=by rw [qpc,constant_prep_return_code]
    exact main_jump_one A tape q _ cq.status code
  have nr:∀j,r.naturals j≤M:=prepBound.1
  have cr:MainScheduleContext r n kd kp:=main_schedule_context_pc q _ n kd kp cq
  let heap:=heapSetup r n
  have heapRun:=main_heap_setup_steps A tape r n kd kp hv rfl cr
  have ch:MainScheduleContext heap n kd kp:=heap_setup_context r n kd kp cr
  have layout:=heap_setup_basis_layout r n
  have nHeap:∀j,heap.naturals j≤M:=heap_setup_naturals r n M (by omega) nr hregion hcap
  have heapEntry:heap.pc=mainEmbedding_5.labels 0:=by
    apply Fin.ext
    change familyLabelStart mainSources 5=familyLabelStart mainSources 5+0
    omega
  let result:=runFrom mainProgram A tape heap (16*n^2+5*n+22)
  have output:=main_initial_output_call A tape heap n kd kp heapEntry ch layout.2.2.1
    layout.2.2.2.1 layout.2.2.2.2.1 layout.2.2.2.2.2.1 layout.2.2.2.2.2.2
  let source:=projectState mainEmbedding_5.toRegisterEmbedding 0 heap
  have sourceOutput:=OutputAssemblyVM.output_initial_entry A tape source b n 0 0 0
    rfl ch.status ch.precision layout.2.2.1 layout.2.2.2.1 layout.2.2.2.2.1 layout.2.2.2.2.2.1 layout.2.2.2.2.2.2
  have hOutEnd:0+4*(n+1)*n≤M:=by
    have hh:4*(n+1)*n≤BFSHeap.stride n:=by dsimp [BFSHeap.stride];nlinarith
    omega
  have outputBound:=linked_output_natural_bounds mainEmbedding_5 (fun _ h=>h) A tape heap
    b n 0 0 0 0 M (16*n^2+5*n+22) hv.1 heapEntry ch.status ch.precision
    layout.2.2.1 layout.2.2.2.1 layout.2.2.2.2.1 layout.2.2.2.2.2.1 layout.2.2.2.2.2.2
    (by intro bad;exact False.elim (bad rfl)) (by intro bad;exact False.elim (bad rfl))
    (by omega) nHeap hOutEnd sourceOutput.2.1 sourceOutput.1.status
  let out:MachineState mainProgram:={result with pc:=mainPC 550}
  have endStep:runFrom mainProgram A tape result 1=out:=by
    have rpc:result.pc=mainEmbedding_5.labels 250:=output.2.1
    have rs:result.status=.running:=output.1.status
    have code:mainProgram.code result.pc=.jump (mainPC 550):=by rw [rpc,initial_output_return_code]
    exact main_jump_one A tape result _ rs code
  have total:33*p.J+16*n^2+5*n+132=1+((33*p.J+61)+(1+(46+((16*n^2+5*n+22)+1)))):=by omega
  have execution:runFrom mainProgram A tape s (33*p.J+16*n^2+5*n+132)=out:=by
    rw [total,runFrom_add,enter,runFrom_add,runFrom_add,qr,runFrom_add,heapRun,runFrom_add,endStep]
  have small (u:MachineState mainProgram) (length:ℕ) (hl:length≤48) (nu:∀r,u.naturals r≤M):
      ∀t,t≤length → ∀r,(runFrom mainProgram A tape u t).naturals r≤M^(2^48):=by
    intro t ht reg
    exact runFrom_prefix_naturals_bound A tape u M 48 (by omega) literal nu t (by omega) reg
  have liftBound (e:ℕ) (he:e≤48) (x:ℕ) (hx:x≤M^(2^e)):x≤M^(2^48):=
    hx.trans (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) he))
  have prefixOutput:=prefix_naturals_append A tape heap result (16*n^2+5*n+22) 1 (M^(2^48)) rfl
    (fun t ht reg=>liftBound 20 (by decide) _ (outputBound.1 t ht reg))
    (small result 1 (by decide) outputBound.2)
  have prefixHeap:=prefix_naturals_append A tape r heap 46 ((16*n^2+5*n+22)+1) (M^(2^48)) heapRun
    (small r 46 (by decide) nr) prefixOutput
  have prefixReturn:=prefix_naturals_append A tape q r 1 (46+((16*n^2+5*n+22)+1)) (M^(2^48)) qr
    (small q 1 (by decide) prepBound.1) prefixHeap
  have prefixPrep:=prefix_naturals_append A tape start q (33*p.J+61) (1+(46+((16*n^2+5*n+22)+1))) (M^(2^48)) rfl
    (fun t ht reg=>liftBound 11 (by decide) _ (prepBound.2 t ht reg)) prefixReturn
  have allPrefix:=prefix_naturals_append A tape s start 1 ((33*p.J+61)+(1+(46+((16*n^2+5*n+22)+1)))) (M^(2^48)) enter
    (small s 1 (by decide) hNat) prefixPrep
  constructor
  · change ∀reg,(runFrom mainProgram A tape s (33*p.J+16*n^2+5*n+132)).naturals reg≤M
    rw [execution]
    exact outputBound.2
  · change ∀t,t≤33*p.J+16*n^2+5*n+132 → ∀reg,(runFrom mainProgram A tape s t).naturals reg≤M^(2^48)
    rw [total]
    exact allPrefix

end SchurFormal.MainVM
