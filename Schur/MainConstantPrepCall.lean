module
public import Schur.MainGridSteps
public import Schur.SamplerConstantPrepBounds
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

structure MainCachedFrame (s t:MachineState mainProgram):Prop where
  status:t.status=.running
  precision:t.precision=s.precision
  bits:t.usedBits=s.usedBits
  memory:t.memory=s.memory
  cacheN:∀j,t.naturals (cacheN j)=s.naturals (cacheN j)
  cacheR:∀j,t.reals (cacheR j)=s.reals (cacheR j)

theorem main_schedule_context_cached (s t:MachineState mainProgram) (n kd kp:ℕ)
    (h:MainScheduleContext s n kd kp) (hf:MainCachedFrame s t):MainScheduleContext t n kd kp:=
  ⟨hf.status,hf.precision.trans h.precision,fun i=>(hf.cacheN _).trans (h.values i),
    (hf.cacheN 0).trans h.zero,(hf.cacheN 1).trans h.one,(hf.cacheN 2).trans h.two,
    (hf.cacheN 3).trans h.four,(hf.cacheN 4).trans h.eight⟩

theorem main_constant_prep_call {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b J:ℕ) (hb:2≤b) (hJ:32≤J)
    (hpc:s.pc=mainEmbedding_4.labels 0) (hs:s.status=.running) (hp:s.precision=some b)
    (hterms:s.naturals (mainN 21)=J)
    (hscaled:roundingUnit b*((J:ℝ)+1)^2≤1/(2:ℝ)^60):
    let out:=runFrom mainProgram A tape s (33*J+61)
    MainCachedFrame s out ∧ out.pc=mainEmbedding_4.labels 410 ∧
      realValue (out.reals (mainR 13))=samplerReducedLog b J 2 ∧
      realValue (out.reals (mainR 22))=samplerRoundedPi b J:=by
  let src:=projectState mainEmbedding_4.toRegisterEmbedding 0 s
  have value:=SamplerEntryVM.constant_prep_evaluate A tape src b J hb hJ rfl hs hp hterms hscaled
  have hf:=kernel_subroutine_call mainEmbedding_4 410 0
    (SamplerEntryVM.entry_control_code _ 410 (by decide)) (fun _ h=>h)
    A tape s (33*J+61) hpc ⟨value.1,value.2.1⟩
  refine ⟨⟨hf.2.1,hf.2.2.2.1.trans (value.2.2.1.trans hp.symm),hf.2.2.2.2.1.trans value.2.2.2.2.1,
    hf.2.2.1.trans value.2.2.2.1,?_,?_⟩,hf.1,?_,?_⟩
  · intro j
    apply hf.2.2.2.2.2.2.2.2
    intro i hi
    have hv:=congrArg Fin.val hi
    have ho:=main_cache_n_outside 4 i j
    change ((mainBlock 4).naturals i).val=(cacheN j).val at hv
    omega
  · intro j
    apply hf.2.2.2.2.2.2.2.1
    intro i hi
    have hv:=congrArg Fin.val hi
    have ho:=main_cache_r_outside 4 i j
    change ((mainBlock 4).reals i).val=(cacheR j).val at hv
    omega
  · exact (congrArg realValue (hf.2.2.2.2.2.1 ⟨13,by change 13<32;decide⟩)).trans value.2.2.2.2.2.1
  · exact (congrArg realValue (hf.2.2.2.2.2.1 ⟨22,by change 22<32;decide⟩)).trans value.2.2.2.2.2.2

end SchurFormal.MainVM
