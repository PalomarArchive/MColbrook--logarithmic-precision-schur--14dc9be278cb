module
public import Schur.MainConstantPrepCall
public section
namespace SchurFormal.MainVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

@[expose] noncomputable def heapOp470 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.reals (mainR 13)
  let v:=Function.update s.reals (cacheR 4) value
  {s with pc:=mainPC 471,reals:=v}

theorem main_heap_step_470 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 470) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp470 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_470,heapOp470,naturalOperation]

@[expose] noncomputable def heapOp471 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.reals (mainR 22)
  let v:=Function.update s.reals (cacheR 5) value
  {s with pc:=mainPC 472,reals:=v}

theorem main_heap_step_471 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 471) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp471 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_471,heapOp471,naturalOperation]

@[expose] noncomputable def heapOp472 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=2^20
  let v:=Function.update s.naturals (cacheN 7) value
  {s with pc:=mainPC 473,naturals:=v}

theorem main_heap_step_472 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 472) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp472 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_472,heapOp472,naturalOperation]

@[expose] noncomputable def heapOp473 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (cacheTable 0)+s.naturals (cacheN 1)
  let v:=Function.update s.naturals (cacheN 5) value
  {s with pc:=mainPC 474,naturals:=v}

theorem main_heap_step_473 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 473) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp473 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_473,heapOp473,naturalOperation]

@[expose] noncomputable def heapOp474 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (cacheN 5)*s.naturals (cacheN 5)
  let v:=Function.update s.naturals (cacheN 5) value
  {s with pc:=mainPC 475,naturals:=v}

theorem main_heap_step_474 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 474) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp474 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_474,heapOp474,naturalOperation]

@[expose] noncomputable def heapOp475 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (cacheN 5)*s.naturals (cacheN 7)
  let v:=Function.update s.naturals (cacheN 5) value
  {s with pc:=mainPC 476,naturals:=v}

theorem main_heap_step_475 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 475) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp475 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_475,heapOp475,naturalOperation]

@[expose] noncomputable def heapOp476 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=0
  let v:=Function.update s.naturals (heapBaseRegister 0) value
  {s with pc:=mainPC 477,naturals:=v}

theorem main_heap_step_476 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 476) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp476 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_476,heapOp476,naturalOperation]

@[expose] noncomputable def heapOp477 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=1
  let v:=Function.update s.naturals (heapBaseRegister 1) value
  {s with pc:=mainPC 478,naturals:=v}

theorem main_heap_step_477 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 477) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp477 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_477,heapOp477,naturalOperation]

@[expose] noncomputable def heapOp478 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (heapBaseRegister 1)*s.naturals (cacheN 5)
  let v:=Function.update s.naturals (heapBaseRegister 1) value
  {s with pc:=mainPC 479,naturals:=v}

theorem main_heap_step_478 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 478) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp478 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_478,heapOp478,naturalOperation]

@[expose] noncomputable def heapOp479 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=2
  let v:=Function.update s.naturals (heapBaseRegister 2) value
  {s with pc:=mainPC 480,naturals:=v}

theorem main_heap_step_479 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 479) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp479 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_479,heapOp479,naturalOperation]

@[expose] noncomputable def heapOp480 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (heapBaseRegister 2)*s.naturals (cacheN 5)
  let v:=Function.update s.naturals (heapBaseRegister 2) value
  {s with pc:=mainPC 481,naturals:=v}

theorem main_heap_step_480 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 480) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp480 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_480,heapOp480,naturalOperation]

@[expose] noncomputable def heapOp481 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=3
  let v:=Function.update s.naturals (heapBaseRegister 3) value
  {s with pc:=mainPC 482,naturals:=v}

theorem main_heap_step_481 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 481) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp481 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_481,heapOp481,naturalOperation]

@[expose] noncomputable def heapOp482 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (heapBaseRegister 3)*s.naturals (cacheN 5)
  let v:=Function.update s.naturals (heapBaseRegister 3) value
  {s with pc:=mainPC 483,naturals:=v}

theorem main_heap_step_482 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 482) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp482 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_482,heapOp482,naturalOperation]

@[expose] noncomputable def heapOp483 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=4
  let v:=Function.update s.naturals (heapBaseRegister 4) value
  {s with pc:=mainPC 484,naturals:=v}

theorem main_heap_step_483 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 483) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp483 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_483,heapOp483,naturalOperation]

@[expose] noncomputable def heapOp484 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (heapBaseRegister 4)*s.naturals (cacheN 5)
  let v:=Function.update s.naturals (heapBaseRegister 4) value
  {s with pc:=mainPC 485,naturals:=v}

theorem main_heap_step_484 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 484) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp484 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_484,heapOp484,naturalOperation]

@[expose] noncomputable def heapOp485 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=5
  let v:=Function.update s.naturals (heapBaseRegister 5) value
  {s with pc:=mainPC 486,naturals:=v}

theorem main_heap_step_485 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 485) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp485 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_485,heapOp485,naturalOperation]

@[expose] noncomputable def heapOp486 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (heapBaseRegister 5)*s.naturals (cacheN 5)
  let v:=Function.update s.naturals (heapBaseRegister 5) value
  {s with pc:=mainPC 487,naturals:=v}

theorem main_heap_step_486 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 486) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp486 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_486,heapOp486,naturalOperation]

@[expose] noncomputable def heapOp487 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=6
  let v:=Function.update s.naturals (heapBaseRegister 6) value
  {s with pc:=mainPC 488,naturals:=v}

theorem main_heap_step_487 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 487) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp487 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_487,heapOp487,naturalOperation]

@[expose] noncomputable def heapOp488 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (heapBaseRegister 6)*s.naturals (cacheN 5)
  let v:=Function.update s.naturals (heapBaseRegister 6) value
  {s with pc:=mainPC 489,naturals:=v}

theorem main_heap_step_488 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 488) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp488 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_488,heapOp488,naturalOperation]

@[expose] noncomputable def heapOp489 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=7
  let v:=Function.update s.naturals (heapBaseRegister 7) value
  {s with pc:=mainPC 490,naturals:=v}

theorem main_heap_step_489 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 489) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp489 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_489,heapOp489,naturalOperation]

@[expose] noncomputable def heapOp490 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (heapBaseRegister 7)*s.naturals (cacheN 5)
  let v:=Function.update s.naturals (heapBaseRegister 7) value
  {s with pc:=mainPC 491,naturals:=v}

theorem main_heap_step_490 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 490) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp490 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_490,heapOp490,naturalOperation]

@[expose] noncomputable def heapOp491 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=8
  let v:=Function.update s.naturals (heapBaseRegister 8) value
  {s with pc:=mainPC 492,naturals:=v}

theorem main_heap_step_491 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 491) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp491 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_491,heapOp491,naturalOperation]

@[expose] noncomputable def heapOp492 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (heapBaseRegister 8)*s.naturals (cacheN 5)
  let v:=Function.update s.naturals (heapBaseRegister 8) value
  {s with pc:=mainPC 493,naturals:=v}

theorem main_heap_step_492 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 492) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp492 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_492,heapOp492,naturalOperation]

@[expose] noncomputable def heapOp493 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=9
  let v:=Function.update s.naturals (heapBaseRegister 9) value
  {s with pc:=mainPC 494,naturals:=v}

theorem main_heap_step_493 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 493) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp493 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_493,heapOp493,naturalOperation]

@[expose] noncomputable def heapOp494 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (heapBaseRegister 9)*s.naturals (cacheN 5)
  let v:=Function.update s.naturals (heapBaseRegister 9) value
  {s with pc:=mainPC 495,naturals:=v}

theorem main_heap_step_494 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 494) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp494 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_494,heapOp494,naturalOperation]

@[expose] noncomputable def heapOp495 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=10
  let v:=Function.update s.naturals (heapBaseRegister 10) value
  {s with pc:=mainPC 496,naturals:=v}

theorem main_heap_step_495 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 495) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp495 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_495,heapOp495,naturalOperation]

@[expose] noncomputable def heapOp496 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (heapBaseRegister 10)*s.naturals (cacheN 5)
  let v:=Function.update s.naturals (heapBaseRegister 10) value
  {s with pc:=mainPC 497,naturals:=v}

theorem main_heap_step_496 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 496) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp496 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_496,heapOp496,naturalOperation]

@[expose] noncomputable def heapOp497 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=11
  let v:=Function.update s.naturals (heapBaseRegister 11) value
  {s with pc:=mainPC 498,naturals:=v}

theorem main_heap_step_497 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 497) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp497 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_497,heapOp497,naturalOperation]

@[expose] noncomputable def heapOp498 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (heapBaseRegister 11)*s.naturals (cacheN 5)
  let v:=Function.update s.naturals (heapBaseRegister 11) value
  {s with pc:=mainPC 499,naturals:=v}

theorem main_heap_step_498 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 498) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp498 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_498,heapOp498,naturalOperation]

@[expose] noncomputable def heapOp499 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=12
  let v:=Function.update s.naturals (heapBaseRegister 12) value
  {s with pc:=mainPC 500,naturals:=v}

theorem main_heap_step_499 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 499) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp499 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_499,heapOp499,naturalOperation]

@[expose] noncomputable def heapOp500 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (heapBaseRegister 12)*s.naturals (cacheN 5)
  let v:=Function.update s.naturals (heapBaseRegister 12) value
  {s with pc:=mainPC 501,naturals:=v}

theorem main_heap_step_500 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 500) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp500 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_500,heapOp500,naturalOperation]

@[expose] noncomputable def heapOp501 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=13
  let v:=Function.update s.naturals (heapBaseRegister 13) value
  {s with pc:=mainPC 502,naturals:=v}

theorem main_heap_step_501 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 501) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp501 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_501,heapOp501,naturalOperation]

@[expose] noncomputable def heapOp502 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (heapBaseRegister 13)*s.naturals (cacheN 5)
  let v:=Function.update s.naturals (heapBaseRegister 13) value
  {s with pc:=mainPC 503,naturals:=v}

theorem main_heap_step_502 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 502) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp502 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_502,heapOp502,naturalOperation]

@[expose] noncomputable def heapOp503 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=14
  let v:=Function.update s.naturals (heapBaseRegister 14) value
  {s with pc:=mainPC 504,naturals:=v}

theorem main_heap_step_503 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 503) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp503 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_503,heapOp503,naturalOperation]

@[expose] noncomputable def heapOp504 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (heapBaseRegister 14)*s.naturals (cacheN 5)
  let v:=Function.update s.naturals (heapBaseRegister 14) value
  {s with pc:=mainPC 505,naturals:=v}

theorem main_heap_step_504 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 504) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp504 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_504,heapOp504,naturalOperation]

@[expose] noncomputable def heapOp505 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=15
  let v:=Function.update s.naturals (heapBaseRegister 15) value
  {s with pc:=mainPC 506,naturals:=v}

theorem main_heap_step_505 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 505) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp505 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_505,heapOp505,naturalOperation]

@[expose] noncomputable def heapOp506 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (heapBaseRegister 15)*s.naturals (cacheN 5)
  let v:=Function.update s.naturals (heapBaseRegister 15) value
  {s with pc:=mainPC 507,naturals:=v}

theorem main_heap_step_506 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 506) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp506 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_506,heapOp506,naturalOperation]

@[expose] noncomputable def heapOp507 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=16
  let v:=Function.update s.naturals (heapBaseRegister 16) value
  {s with pc:=mainPC 508,naturals:=v}

theorem main_heap_step_507 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 507) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp507 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_507,heapOp507,naturalOperation]

@[expose] noncomputable def heapOp508 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (heapBaseRegister 16)*s.naturals (cacheN 5)
  let v:=Function.update s.naturals (heapBaseRegister 16) value
  {s with pc:=mainPC 509,naturals:=v}

theorem main_heap_step_508 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 508) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp508 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_508,heapOp508,naturalOperation]

@[expose] noncomputable def heapOp509 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (cacheTable 0)*s.naturals (cacheTable 0)
  let v:=Function.update s.naturals (cacheN 700) value
  {s with pc:=mainPC 510,naturals:=v}

theorem main_heap_step_509 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 509) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp509 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_509,heapOp509,naturalOperation]

@[expose] noncomputable def heapOp510 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (cacheN 700)*s.naturals (cacheTable 0)
  let v:=Function.update s.naturals (cacheN 700) value
  {s with pc:=mainPC 511,naturals:=v}

theorem main_heap_step_510 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 510) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp510 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_510,heapOp510,naturalOperation]

@[expose] noncomputable def heapOp511 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (cacheTable 0)+s.naturals (cacheN 0)
  let v:=Function.update s.naturals (mainN 32) value
  {s with pc:=mainPC 512,naturals:=v}

theorem main_heap_step_511 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 511) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp511 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_511,heapOp511,naturalOperation]

@[expose] noncomputable def heapOp512 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (cacheN 0)+s.naturals (cacheN 0)
  let v:=Function.update s.naturals (mainN 33) value
  {s with pc:=mainPC 513,naturals:=v}

theorem main_heap_step_512 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 512) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp512 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_512,heapOp512,naturalOperation]

@[expose] noncomputable def heapOp513 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (cacheN 0)+s.naturals (cacheN 0)
  let v:=Function.update s.naturals (mainN 34) value
  {s with pc:=mainPC 514,naturals:=v}

theorem main_heap_step_513 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 513) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp513 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_513,heapOp513,naturalOperation]

@[expose] noncomputable def heapOp514 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (cacheN 0)+s.naturals (cacheN 0)
  let v:=Function.update s.naturals (mainN 35) value
  {s with pc:=mainPC 515,naturals:=v}

theorem main_heap_step_514 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 514) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp514 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_514,heapOp514,naturalOperation]

@[expose] noncomputable def heapOp515 (s:MachineState mainProgram):MachineState mainProgram:=
  let value:=s.naturals (cacheN 0)+s.naturals (cacheN 0)
  let v:=Function.update s.naturals (mainN 36) value
  {s with pc:=mainEntry 5,naturals:=v}

theorem main_heap_step_515 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 515) (hs:s.status=.running):
    runFrom mainProgram A tape s 1=heapOp515 s:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,main_code_515,heapOp515,naturalOperation]

@[expose] noncomputable def heapChunk470 (s:MachineState mainProgram):MachineState mainProgram:=(heapOp475 (heapOp474 (heapOp473 (heapOp472 (heapOp471 (heapOp470 s))))))

theorem main_heap_chunk_470 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 470) (hs:s.status=.running):
    runFrom mainProgram A tape s 6=heapChunk470 s:=by
  rw [show 6=1+5 by decide,runFrom_add,main_heap_step_470 A tape s hpc hs]
  rw [show 5=1+4 by decide,runFrom_add,main_heap_step_471 A tape (heapOp470 s) rfl hs]
  rw [show 4=1+3 by decide,runFrom_add,main_heap_step_472 A tape (heapOp471 (heapOp470 s)) rfl hs]
  rw [show 3=1+2 by decide,runFrom_add,main_heap_step_473 A tape (heapOp472 (heapOp471 (heapOp470 s))) rfl hs]
  rw [show 2=1+1 by decide,runFrom_add,main_heap_step_474 A tape (heapOp473 (heapOp472 (heapOp471 (heapOp470 s)))) rfl hs]
  exact main_heap_step_475 A tape (heapOp474 (heapOp473 (heapOp472 (heapOp471 (heapOp470 s))))) rfl hs

@[expose] noncomputable def heapChunk476 (s:MachineState mainProgram):MachineState mainProgram:=(heapOp481 (heapOp480 (heapOp479 (heapOp478 (heapOp477 (heapOp476 s))))))

theorem main_heap_chunk_476 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 476) (hs:s.status=.running):
    runFrom mainProgram A tape s 6=heapChunk476 s:=by
  rw [show 6=1+5 by decide,runFrom_add,main_heap_step_476 A tape s hpc hs]
  rw [show 5=1+4 by decide,runFrom_add,main_heap_step_477 A tape (heapOp476 s) rfl hs]
  rw [show 4=1+3 by decide,runFrom_add,main_heap_step_478 A tape (heapOp477 (heapOp476 s)) rfl hs]
  rw [show 3=1+2 by decide,runFrom_add,main_heap_step_479 A tape (heapOp478 (heapOp477 (heapOp476 s))) rfl hs]
  rw [show 2=1+1 by decide,runFrom_add,main_heap_step_480 A tape (heapOp479 (heapOp478 (heapOp477 (heapOp476 s)))) rfl hs]
  exact main_heap_step_481 A tape (heapOp480 (heapOp479 (heapOp478 (heapOp477 (heapOp476 s))))) rfl hs

@[expose] noncomputable def heapChunk482 (s:MachineState mainProgram):MachineState mainProgram:=(heapOp487 (heapOp486 (heapOp485 (heapOp484 (heapOp483 (heapOp482 s))))))

theorem main_heap_chunk_482 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 482) (hs:s.status=.running):
    runFrom mainProgram A tape s 6=heapChunk482 s:=by
  rw [show 6=1+5 by decide,runFrom_add,main_heap_step_482 A tape s hpc hs]
  rw [show 5=1+4 by decide,runFrom_add,main_heap_step_483 A tape (heapOp482 s) rfl hs]
  rw [show 4=1+3 by decide,runFrom_add,main_heap_step_484 A tape (heapOp483 (heapOp482 s)) rfl hs]
  rw [show 3=1+2 by decide,runFrom_add,main_heap_step_485 A tape (heapOp484 (heapOp483 (heapOp482 s))) rfl hs]
  rw [show 2=1+1 by decide,runFrom_add,main_heap_step_486 A tape (heapOp485 (heapOp484 (heapOp483 (heapOp482 s)))) rfl hs]
  exact main_heap_step_487 A tape (heapOp486 (heapOp485 (heapOp484 (heapOp483 (heapOp482 s))))) rfl hs

@[expose] noncomputable def heapChunk488 (s:MachineState mainProgram):MachineState mainProgram:=(heapOp493 (heapOp492 (heapOp491 (heapOp490 (heapOp489 (heapOp488 s))))))

theorem main_heap_chunk_488 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 488) (hs:s.status=.running):
    runFrom mainProgram A tape s 6=heapChunk488 s:=by
  rw [show 6=1+5 by decide,runFrom_add,main_heap_step_488 A tape s hpc hs]
  rw [show 5=1+4 by decide,runFrom_add,main_heap_step_489 A tape (heapOp488 s) rfl hs]
  rw [show 4=1+3 by decide,runFrom_add,main_heap_step_490 A tape (heapOp489 (heapOp488 s)) rfl hs]
  rw [show 3=1+2 by decide,runFrom_add,main_heap_step_491 A tape (heapOp490 (heapOp489 (heapOp488 s))) rfl hs]
  rw [show 2=1+1 by decide,runFrom_add,main_heap_step_492 A tape (heapOp491 (heapOp490 (heapOp489 (heapOp488 s)))) rfl hs]
  exact main_heap_step_493 A tape (heapOp492 (heapOp491 (heapOp490 (heapOp489 (heapOp488 s))))) rfl hs

@[expose] noncomputable def heapChunk494 (s:MachineState mainProgram):MachineState mainProgram:=(heapOp499 (heapOp498 (heapOp497 (heapOp496 (heapOp495 (heapOp494 s))))))

theorem main_heap_chunk_494 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 494) (hs:s.status=.running):
    runFrom mainProgram A tape s 6=heapChunk494 s:=by
  rw [show 6=1+5 by decide,runFrom_add,main_heap_step_494 A tape s hpc hs]
  rw [show 5=1+4 by decide,runFrom_add,main_heap_step_495 A tape (heapOp494 s) rfl hs]
  rw [show 4=1+3 by decide,runFrom_add,main_heap_step_496 A tape (heapOp495 (heapOp494 s)) rfl hs]
  rw [show 3=1+2 by decide,runFrom_add,main_heap_step_497 A tape (heapOp496 (heapOp495 (heapOp494 s))) rfl hs]
  rw [show 2=1+1 by decide,runFrom_add,main_heap_step_498 A tape (heapOp497 (heapOp496 (heapOp495 (heapOp494 s)))) rfl hs]
  exact main_heap_step_499 A tape (heapOp498 (heapOp497 (heapOp496 (heapOp495 (heapOp494 s))))) rfl hs

@[expose] noncomputable def heapChunk500 (s:MachineState mainProgram):MachineState mainProgram:=(heapOp505 (heapOp504 (heapOp503 (heapOp502 (heapOp501 (heapOp500 s))))))

theorem main_heap_chunk_500 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 500) (hs:s.status=.running):
    runFrom mainProgram A tape s 6=heapChunk500 s:=by
  rw [show 6=1+5 by decide,runFrom_add,main_heap_step_500 A tape s hpc hs]
  rw [show 5=1+4 by decide,runFrom_add,main_heap_step_501 A tape (heapOp500 s) rfl hs]
  rw [show 4=1+3 by decide,runFrom_add,main_heap_step_502 A tape (heapOp501 (heapOp500 s)) rfl hs]
  rw [show 3=1+2 by decide,runFrom_add,main_heap_step_503 A tape (heapOp502 (heapOp501 (heapOp500 s))) rfl hs]
  rw [show 2=1+1 by decide,runFrom_add,main_heap_step_504 A tape (heapOp503 (heapOp502 (heapOp501 (heapOp500 s)))) rfl hs]
  exact main_heap_step_505 A tape (heapOp504 (heapOp503 (heapOp502 (heapOp501 (heapOp500 s))))) rfl hs

@[expose] noncomputable def heapChunk506 (s:MachineState mainProgram):MachineState mainProgram:=(heapOp511 (heapOp510 (heapOp509 (heapOp508 (heapOp507 (heapOp506 s))))))

theorem main_heap_chunk_506 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 506) (hs:s.status=.running):
    runFrom mainProgram A tape s 6=heapChunk506 s:=by
  rw [show 6=1+5 by decide,runFrom_add,main_heap_step_506 A tape s hpc hs]
  rw [show 5=1+4 by decide,runFrom_add,main_heap_step_507 A tape (heapOp506 s) rfl hs]
  rw [show 4=1+3 by decide,runFrom_add,main_heap_step_508 A tape (heapOp507 (heapOp506 s)) rfl hs]
  rw [show 3=1+2 by decide,runFrom_add,main_heap_step_509 A tape (heapOp508 (heapOp507 (heapOp506 s))) rfl hs]
  rw [show 2=1+1 by decide,runFrom_add,main_heap_step_510 A tape (heapOp509 (heapOp508 (heapOp507 (heapOp506 s)))) rfl hs]
  exact main_heap_step_511 A tape (heapOp510 (heapOp509 (heapOp508 (heapOp507 (heapOp506 s))))) rfl hs

@[expose] noncomputable def heapChunk512 (s:MachineState mainProgram):MachineState mainProgram:=(heapOp515 (heapOp514 (heapOp513 (heapOp512 s))))

theorem main_heap_chunk_512 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 512) (hs:s.status=.running):
    runFrom mainProgram A tape s 4=heapChunk512 s:=by
  rw [show 4=1+3 by decide,runFrom_add,main_heap_step_512 A tape s hpc hs]
  rw [show 3=1+2 by decide,runFrom_add,main_heap_step_513 A tape (heapOp512 s) rfl hs]
  rw [show 2=1+1 by decide,runFrom_add,main_heap_step_514 A tape (heapOp513 (heapOp512 s)) rfl hs]
  exact main_heap_step_515 A tape (heapOp514 (heapOp513 (heapOp512 s))) rfl hs

end SchurFormal.MainVM
