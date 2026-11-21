module
public import Schur.MainHeapSetupSteps
public import Schur.BFSHeapLayout
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

@[expose] noncomputable def heapSetup (s:MachineState mainProgram) (n:ℕ):MachineState mainProgram:=
  let stride:=(n+1)*(n+1)*2^20
  let a:=Function.update s.naturals (cacheN 7) (2^20)
  let a:=Function.update a (cacheN 5) stride
  let a:=Function.update a (heapBaseRegister 0) (0*stride)
  let a:=Function.update a (heapBaseRegister 1) (1*stride)
  let a:=Function.update a (heapBaseRegister 2) (2*stride)
  let a:=Function.update a (heapBaseRegister 3) (3*stride)
  let a:=Function.update a (heapBaseRegister 4) (4*stride)
  let a:=Function.update a (heapBaseRegister 5) (5*stride)
  let a:=Function.update a (heapBaseRegister 6) (6*stride)
  let a:=Function.update a (heapBaseRegister 7) (7*stride)
  let a:=Function.update a (heapBaseRegister 8) (8*stride)
  let a:=Function.update a (heapBaseRegister 9) (9*stride)
  let a:=Function.update a (heapBaseRegister 10) (10*stride)
  let a:=Function.update a (heapBaseRegister 11) (11*stride)
  let a:=Function.update a (heapBaseRegister 12) (12*stride)
  let a:=Function.update a (heapBaseRegister 13) (13*stride)
  let a:=Function.update a (heapBaseRegister 14) (14*stride)
  let a:=Function.update a (heapBaseRegister 15) (15*stride)
  let a:=Function.update a (heapBaseRegister 16) (16*stride)
  let a:=Function.update a (cacheN 700) (n*n*n)
  let a:=Function.update a (mainN 32) n
  let a:=Function.update a (mainN 33) 0
  let a:=Function.update a (mainN 34) 0
  let a:=Function.update a (mainN 35) 0
  let a:=Function.update a (mainN 36) 0
  let r:=Function.update s.reals (cacheR 4) (s.reals (mainR 13))
  let r:=Function.update r (cacheR 5) (s.reals (mainR 22))
  {s with pc:=mainEntry 5,naturals:=a,reals:=r}

theorem heap_setup_chunks (s:MachineState mainProgram) (n kd kp:ℕ)
    (hv:Valid n kd kp) (h:MainScheduleContext s n kd kp):
    (heapChunk512 (heapChunk506 (heapChunk500 (heapChunk494 (heapChunk488 (heapChunk482 (heapChunk476 (heapChunk470 s))))))))=heapSetup s n:=by
  have hn:s.naturals (cacheTable 0)=n:=(h.values 0).trans (scheduleValue_order n kd kp hv)
  have hn16:s.naturals (cacheN 16)=n:=hn
  have hR:mainR 22≠cacheR 4:=mainR_ne_cacheR 22 4
  apply main_state_ext
  all_goals simp [heapSetup,heapChunk470,heapChunk476,heapChunk482,heapChunk488,heapChunk494,heapChunk500,heapChunk506,heapChunk512,
    heapOp470,heapOp471,heapOp472,heapOp473,heapOp474,heapOp475,heapOp476,heapOp477,heapOp478,heapOp479,heapOp480,heapOp481,heapOp482,heapOp483,heapOp484,heapOp485,heapOp486,heapOp487,heapOp488,heapOp489,heapOp490,heapOp491,heapOp492,heapOp493,heapOp494,heapOp495,heapOp496,heapOp497,heapOp498,heapOp499,heapOp500,heapOp501,heapOp502,heapOp503,heapOp504,heapOp505,heapOp506,heapOp507,heapOp508,heapOp509,heapOp510,heapOp511,heapOp512,heapOp513,heapOp514,heapOp515,hn,hn16,hR,h.zero,h.one,
    cacheTable,heapBaseRegister,cacheN_injective.eq_iff,cacheR_injective.eq_iff,
    mainN_injective.eq_iff,mainN_ne_cacheN,cacheN_ne_mainN,cacheR_ne_mainR,mainR_ne_cacheR,
    Function.update_apply]

theorem main_heap_setup_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (order kd kp:ℕ) (hv:Valid order kd kp)
    (hpc:s.pc=mainPC 470) (h:MainScheduleContext s order kd kp):
    runFrom mainProgram A tape s 46=heapSetup s order:=by
  rw [show 46=6+40 by decide,runFrom_add,main_heap_chunk_470 A tape s hpc h.status]
  rw [show 40=6+34 by decide,runFrom_add,main_heap_chunk_476 A tape (heapChunk470 s) rfl h.status]
  rw [show 34=6+28 by decide,runFrom_add,main_heap_chunk_482 A tape (heapChunk476 (heapChunk470 s)) rfl h.status]
  rw [show 28=6+22 by decide,runFrom_add,main_heap_chunk_488 A tape (heapChunk482 (heapChunk476 (heapChunk470 s))) rfl h.status]
  rw [show 22=6+16 by decide,runFrom_add,main_heap_chunk_494 A tape (heapChunk488 (heapChunk482 (heapChunk476 (heapChunk470 s)))) rfl h.status]
  rw [show 16=6+10 by decide,runFrom_add,main_heap_chunk_500 A tape (heapChunk494 (heapChunk488 (heapChunk482 (heapChunk476 (heapChunk470 s))))) rfl h.status]
  rw [show 10=6+4 by decide,runFrom_add,main_heap_chunk_506 A tape (heapChunk500 (heapChunk494 (heapChunk488 (heapChunk482 (heapChunk476 (heapChunk470 s)))))) rfl h.status]
  rw [main_heap_chunk_512 A tape (heapChunk506 (heapChunk500 (heapChunk494 (heapChunk488 (heapChunk482 (heapChunk476 (heapChunk470 s))))))) rfl h.status]
  exact heap_setup_chunks s order kd kp hv h

end SchurFormal.MainVM
