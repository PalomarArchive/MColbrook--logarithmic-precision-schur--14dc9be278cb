module
public import Schur.MainPreparation
public import Schur.MainPowerCalls
public import Schur.MainScheduleValues
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

structure MainScheduleContext (s:MachineState mainProgram) (n kd kp:ℕ):Prop where
  status:s.status=.running
  precision:s.precision=some (requestedPrecision n kd kp)
  values:∀i:Fin 441,s.naturals (cacheTable i)=scheduleValue n kd kp i
  zero:s.naturals (cacheN 0)=0
  one:s.naturals (cacheN 1)=1
  two:s.naturals (cacheN 2)=2
  four:s.naturals (cacheN 3)=4
  eight:s.naturals (cacheN 4)=8

theorem main_prepared_context (s:MachineState mainProgram) (n kd kp:ℕ) (h:MainPrepared s n kd kp):
    MainScheduleContext s n kd kp:=
  ⟨h.status,h.precision,h.table,h.zero,h.one,h.two,h.four,h.eight⟩

theorem main_schedule_context_power (s t:MachineState mainProgram) (n kd kp:ℕ)
    (h:MainScheduleContext s n kd kp) (frame:MainPowerFrame s t):MainScheduleContext t n kd kp:=by
  have nc (i:Fin 1024):t.naturals (cacheN i)=s.naturals (cacheN i):=by
    apply frame.naturals
    change 8≤familyNaturalCount mainSources+512+i.val
    omega
  have nt (i:Fin 441):t.naturals (cacheTable i)=s.naturals (cacheTable i):=by
    apply frame.naturals
    rw [cacheTable_address]
    change 8≤familyNaturalCount mainSources+528+i.val
    omega
  exact ⟨frame.status,frame.precision.trans h.precision,fun i=>(nt i).trans (h.values i),
    (nc 0).trans h.zero,(nc 1).trans h.one,(nc 2).trans h.two,(nc 3).trans h.four,(nc 4).trans h.eight⟩

theorem main_schedule_context_pc (s:MachineState mainProgram) (pc:Fin (mainShape.extraLabels+1))
    (n kd kp:ℕ) (h:MainScheduleContext s n kd kp):MainScheduleContext {s with pc:=pc} n kd kp:=
  ⟨h.status,h.precision,h.values,h.zero,h.one,h.two,h.four,h.eight⟩

theorem main_schedule_context_low_update (s:MachineState mainProgram) (n kd kp:ℕ)
    (h:MainScheduleContext s n kd kp) (i:Fin 512) (hi:i.val<512) (value:ℕ)
    (pc:Fin (mainShape.extraLabels+1)):
    MainScheduleContext {s with pc:=pc,naturals:=Function.update s.naturals (mainN i) value} n kd kp:=by
  have hc (j:Fin 1024):cacheN j≠mainN i:=by
    intro he
    have hv:=congrArg Fin.val he
    change familyNaturalCount mainSources+512+j.val=i.val at hv
    omega
  have ht (j:Fin 441):cacheTable j≠mainN i:=hc ⟨16+j.val,by have:=j.isLt;omega⟩
  constructor
  · exact h.status
  · exact h.precision
  · intro j
    simpa [Function.update_apply,ht j] using h.values j
  all_goals simpa [Function.update_apply,hc] using (by first | exact h.zero | exact h.one | exact h.two | exact h.four | exact h.eight)

end SchurFormal.MainVM
