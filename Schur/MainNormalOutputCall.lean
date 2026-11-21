module
public import Schur.MainCallCache
public import Schur.OutputAssemblyNormal
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem main_normal_output_call {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (n kd kp qbase tbase base:ℕ)
    (hpc:s.pc=mainEmbedding_10.labels 0) (h:MainScheduleContext s n kd kp)
    (hn:s.naturals (mainN 32)=n) (hmode:s.naturals (mainN 33)=1)
    (hq:s.naturals (mainN 34)=qbase) (ht:s.naturals (mainN 35)=tbase)
    (ho:s.naturals (mainN 36)=base)
    (hqSep:qbase+2*n*n≤base) (htSep:tbase+2*n*n≤base):
    let out:=runFrom mainProgram A tape s (48*n^2+38)
    MainScheduleContext out n kd kp ∧ out.pc=mainEmbedding_10.labels 250 ∧
      out.usedBits=s.usedBits ∧ out.naturals (mainN 36)=base ∧
      outputMatrix out.memory base n 0=(fun i j=>MultiplyVM.memoryComplex s.memory qbase n i.val j.val) ∧
      outputMatrix out.memory base n 1=(fun i j=>MultiplyVM.memoryComplex s.memory tbase n i.val j.val) ∧
      (∀j,out.naturals (cacheN j)=s.naturals (cacheN j)) ∧
      ∀j,out.reals (cacheR j)=s.reals (cacheR j):=by
  let src:=projectState mainEmbedding_10.toRegisterEmbedding 0 s
  let b:=requestedPrecision n kd kp
  have value:=OutputAssemblyVM.output_normal_entry A tape src b n 1 qbase tbase base
    rfl h.status h.precision hn hmode (by decide) hq ht ho hqSep htSep
  have hf:=kernel_subroutine_call mainEmbedding_10 250 36 OutputAssemblyVM.output_code_250
    (fun _ h=>h) A tape s (48*n^2+38) hpc ⟨value.2.1,value.1.status⟩
  have cacheNat:∀j,(runFrom mainProgram A tape s (48*n^2+38)).naturals (cacheN j)=s.naturals (cacheN j):=by
    intro j
    exact hf.2.2.2.2.2.2.2.2 _ (main_block_natural_cache_disjoint 10 mainEmbedding_10 (fun _=>rfl) j)
  refine ⟨main_context_transport s _ n kd kp h hf.2.1
    (hf.2.2.2.1.trans (value.1.precision.trans h.precision.symm)) cacheNat,hf.1,
    hf.2.2.2.2.1.trans value.2.2.1,?_,?_,?_,cacheNat,?_⟩
  · exact (hf.2.2.2.2.2.2.1 ⟨36,by change 36<64;decide⟩).trans value.1.outbase
  · rw [hf.2.2.1]
    exact value.2.2.2.1
  · rw [hf.2.2.1]
    exact value.2.2.2.2
  · intro j
    exact hf.2.2.2.2.2.2.2.1 _ (main_block_real_cache_disjoint 10 mainEmbedding_10 (fun _=>rfl) j)

theorem main_final_output_return_code:mainProgram.code (mainEmbedding_10.labels 250)=.jump (mainPC 950):=by
  exact main_return_code_10

theorem main_normal_output_halt {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (n kd kp qbase tbase base:ℕ)
    (hpc:s.pc=mainEmbedding_10.labels 0) (h:MainScheduleContext s n kd kp)
    (hn:s.naturals (mainN 32)=n) (hmode:s.naturals (mainN 33)=1)
    (hq:s.naturals (mainN 34)=qbase) (ht:s.naturals (mainN 35)=tbase)
    (ho:s.naturals (mainN 36)=base)
    (hqSep:qbase+2*n*n≤base) (htSep:tbase+2*n*n≤base):
    let out:=runFrom mainProgram A tape s (48*n^2+40)
    out.status=.halted base ∧ out.precision=s.precision ∧ out.usedBits=s.usedBits ∧
      representedOutput (n:=n) out=
        ((fun i j=>MultiplyVM.memoryComplex s.memory qbase n i.val j.val),
         (fun i j=>MultiplyVM.memoryComplex s.memory tbase n i.val j.val)):=by
  let result:=runFrom mainProgram A tape s (48*n^2+38)
  have call:=main_normal_output_call A tape s n kd kp qbase tbase base hpc h hn hmode hq ht ho hqSep htSep
  have pc:result.pc=mainEmbedding_10.labels 250:=call.2.1
  have status:result.status=.running:=call.1.status
  have pointer:result.naturals (mainN 36)=base:=call.2.2.2.1
  have code:mainProgram.code result.pc=.jump (mainPC 950):=by rw [pc,main_final_output_return_code]
  let final:MachineState mainProgram:={result with pc:=mainPC 950,status:=.halted base}
  have tail:runFrom mainProgram A tape result 2=final:=by
    apply main_state_ext
    all_goals simp [runFrom,transition,code,status,main_code_950,pointer,final]
  have execution:runFrom mainProgram A tape s (48*n^2+40)=final:=by
    rw [show 48*n^2+40=(48*n^2+38)+2 by omega,runFrom_add,tail]
  change let out:=runFrom mainProgram A tape s (48*n^2+40); _
  rw [execution]
  refine ⟨rfl,call.1.precision.trans h.precision.symm,call.2.2.1,?_⟩
  rw [representedOutput_eq_outputMatrix final base rfl]
  exact Prod.ext call.2.2.2.2.1 call.2.2.2.2.2.1

end SchurFormal.MainVM
