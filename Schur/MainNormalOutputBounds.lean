module
public import Schur.MainNormalOutputCall
public import Schur.OutputAssemblyLinkedBounds
public import Schur.MainHeapEnvelope
public import Schur.MainSimpleControl
public import Schur.NativeSubroutineBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeControl.Compiler ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

theorem main_output_native_room (n kd kp:ℕ) (hv:Valid n kd kp):
    BFSHeap.base n .output+4*(n+1)*n≤mainNativeEnvelope n kd kp:=by
  have room:=main_envelope_heap_capacity n kd kp hv
  have hs:4*(n+1)*n≤BFSHeap.stride n:=by
    dsimp only [BFSHeap.stride]
    norm_num
    nlinarith [Nat.zero_le n]
  change 16*BFSHeap.stride n+4*(n+1)*n≤_
  change 17*BFSHeap.stride n+1+1≤_ at room
  omega

theorem main_normal_output_natural_bounds {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:FairBitTape cap)
    (s:MachineState mainProgram) (n kd kp qbase tbase base M:ℕ) (hn0:1≤n)
    (hpc:s.pc=mainEmbedding_10.labels 0) (h:MainScheduleContext s n kd kp)
    (hn:s.naturals (mainN 32)=n) (hmode:s.naturals (mainN 33)=1)
    (hq:s.naturals (mainN 34)=qbase) (ht:s.naturals (mainN 35)=tbase)
    (ho:s.naturals (mainN 36)=base)
    (hqSep:qbase+2*n*n≤base) (htSep:tbase+2*n*n≤base)
    (hM:4≤M) (hNat:∀r,s.naturals r≤M) (hend:base+4*(n+1)*n≤M)
    (hLiteral:NativeLiteralBound mainProgram M):
    (∀r,(runFrom mainProgram A tape s (48*n^2+40)).naturals r≤M) ∧
      ∀t,t≤48*n^2+40 → ∀r,(runFrom mainProgram A tape s t).naturals r≤M^(2^20):=by
  let b:=requestedPrecision n kd kp
  let src:=projectState mainEmbedding_10.toRegisterEmbedding 0 s
  have value:=OutputAssemblyVM.output_normal_entry A tape src b n 1 qbase tbase base
    rfl h.status h.precision hn hmode (by decide) hq ht ho hqSep htSep
  have bounds:=linked_output_natural_bounds mainEmbedding_10 (fun _ hh=>hh)
    A tape s b n 1 qbase tbase base M (48*n^2+38) hn0 hpc h.status h.precision hn hmode
    hq ht ho (fun _=>hqSep) (fun _=>htSep) hM hNat hend value.2.1 value.1.status
  let q:=runFrom mainProgram A tape s (48*n^2+38)
  have call:=main_normal_output_call A tape s n kd kp qbase tbase base hpc h hn hmode hq ht ho hqSep htSep
  have qpc:q.pc=mainEmbedding_10.labels 250:=call.2.1
  have qs:q.status=.running:=call.1.status
  have pointer:q.naturals (mainN 36)=base:=call.2.2.2.1
  have code:mainProgram.code q.pc=.jump (mainPC 950):=by rw [qpc,main_final_output_return_code]
  let final:MachineState mainProgram:={q with pc:=mainPC 950,status:=.halted base}
  have tail:runFrom mainProgram A tape q 2=final:=by
    apply main_state_ext
    all_goals simp [runFrom,transition,code,qs,main_code_950,pointer,final]
  have execution:runFrom mainProgram A tape s (48*n^2+40)=final:=by
    rw [show 48*n^2+40=(48*n^2+38)+2 by omega,runFrom_add,tail]
  have finalPrefix:=runFrom_prefix_naturals_bound A tape q M 20 (by omega) hLiteral bounds.2
  constructor
  · rw [execution]
    exact bounds.2
  · have allPrefix:=prefix_naturals_append A tape s q (48*n^2+38) 2 (M^(2^20)) rfl bounds.1
      (fun t ht r=>finalPrefix t (by omega) r)
    simpa only [show (48*n^2+38)+2=48*n^2+40 by omega] using allPrefix

end SchurFormal.MainVM
