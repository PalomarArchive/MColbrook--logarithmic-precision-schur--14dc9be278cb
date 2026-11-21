module
public import Schur.MainConstantPrepCall
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

theorem main_block_natural_cache_disjoint (i:Fin 11)
    (e:SubroutineEmbedding (mainSources i) mainProgram)
    (hn:∀r,e.naturals r=(mainBlock i).naturals r) (j:Fin 1024):
    ∀r,e.naturals r≠cacheN j:=by
  intro r he
  have hv:=congrArg Fin.val he
  rw [hn] at hv
  have hh:=main_cache_n_outside i r j
  omega

theorem main_block_real_cache_disjoint (i:Fin 11)
    (e:SubroutineEmbedding (mainSources i) mainProgram)
    (hr:∀r,e.reals r=(mainBlock i).reals r) (j:Fin 128):
    ∀r,e.reals r≠cacheR j:=by
  intro r he
  have hv:=congrArg Fin.val he
  rw [hr] at hv
  have hh:=main_cache_r_outside i r j
  omega

theorem main_context_transport (s t:MachineState mainProgram) (n kd kp:ℕ)
    (h:MainScheduleContext s n kd kp)
    (hs:t.status=.running) (hp:t.precision=s.precision)
    (hn:∀j,t.naturals (cacheN j)=s.naturals (cacheN j)):
    MainScheduleContext t n kd kp:=
  ⟨hs,hp.trans h.precision,fun i=>(hn _).trans (h.values i),
    (hn 0).trans h.zero,(hn 1).trans h.one,(hn 2).trans h.two,(hn 3).trans h.four,(hn 4).trans h.eight⟩

end SchurFormal.MainVM
