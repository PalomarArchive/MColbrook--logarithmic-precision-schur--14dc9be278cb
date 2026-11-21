module
public import Schur.MainCallCache
public import Schur.MainThresholdSteps
public import Schur.MainGridSteps
public section
namespace SchurFormal.MainVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

@[expose] noncomputable def formationSetupOp550 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=naturalOperation .add (s.naturals (cacheTable 0)) (s.naturals (cacheN 0))
  let vv:=Function.update s.naturals (mainN 128) value
  {s with pc:=mainPC 551,naturals:=vv}

theorem formationSetup_step_550 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 550)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=formationSetupOp550 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_550,formationSetupOp550,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def formationSetupOp551 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=naturalOperation .add (s.naturals (heapBaseRegister 1)) (s.naturals (cacheN 0))
  let vv:=Function.update s.naturals (mainN 129) value
  {s with pc:=mainPC 552,naturals:=vv}

theorem formationSetup_step_551 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 551)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=formationSetupOp551 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_551,formationSetupOp551,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def formationSetupOp552 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=naturalOperation .add (s.naturals (heapBaseRegister 9)) (s.naturals (cacheN 0))
  let vv:=Function.update s.naturals (mainN 130) value
  {s with pc:=mainPC 553,naturals:=vv}

theorem formationSetup_step_552 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 552)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=formationSetupOp552 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_552,formationSetupOp552,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def formationSetupOp553 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=naturalOperation .add (s.naturals (heapBaseRegister 7)) (s.naturals (cacheN 0))
  let vv:=Function.update s.naturals (mainN 131) value
  {s with pc:=mainPC 554,naturals:=vv}

theorem formationSetup_step_553 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 553)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=formationSetupOp553 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_553,formationSetupOp553,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def formationSetupOp554 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=naturalOperation .add (s.naturals (heapBaseRegister 2)) (s.naturals (cacheN 0))
  let vv:=Function.update s.naturals (mainN 132) value
  {s with pc:=mainPC 555,naturals:=vv}

theorem formationSetup_step_554 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 554)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=formationSetupOp554 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_554,formationSetupOp554,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def formationSetupOp555 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=naturalOperation .add (s.naturals (cacheTable 180)) (s.naturals (cacheN 0))
  let vv:=Function.update s.naturals (mainN 133) value
  {s with pc:=mainPC 556,naturals:=vv}

theorem formationSetup_step_555 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 555)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=formationSetupOp555 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_555,formationSetupOp555,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def formationSetupOp556 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=naturalOperation .add (s.naturals (cacheTable 190)) (s.naturals (cacheN 0))
  let vv:=Function.update s.naturals (mainN 134) value
  {s with pc:=mainPC 557,naturals:=vv}

theorem formationSetup_step_556 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 556)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=formationSetupOp556 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_556,formationSetupOp556,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def formationSetupOp557 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=naturalOperation .add (s.naturals (cacheTable 18)) (s.naturals (cacheN 0))
  let vv:=Function.update s.naturals (mainN 135) value
  {s with pc:=mainPC 558,naturals:=vv}

theorem formationSetup_step_557 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 557)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=formationSetupOp557 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_557,formationSetupOp557,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def formationSetupOp558 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=naturalOperation .add (s.naturals (cacheN 700)) (s.naturals (cacheN 0))
  let vv:=Function.update s.naturals (mainN 136) value
  {s with pc:=mainPC 559,naturals:=vv}

theorem formationSetup_step_558 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 558)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=formationSetupOp558 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_558,formationSetupOp558,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def formationSetupOp559 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=s.reals (cacheR 0)
  let vv:=Function.update s.reals (mainR 32) value
  {s with pc:=mainPC 560,reals:=vv}

theorem formationSetup_step_559 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 559)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=formationSetupOp559 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_559,formationSetupOp559,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def formationSetupOp560 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=s.reals (cacheR 4)
  let vv:=Function.update s.reals (mainR 33) value
  {s with pc:=mainPC 561,reals:=vv}

theorem formationSetup_step_560 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 560)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=formationSetupOp560 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_560,formationSetupOp560,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def formationSetupOp561 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=s.reals (cacheR 5)
  let vv:=Function.update s.reals (mainR 34) value
  {s with pc:=mainEntry 6,reals:=vv}

theorem formationSetup_step_561 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 561)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=formationSetupOp561 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_561,formationSetupOp561,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def formationSetup (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=(formationSetupOp561 (formationSetupOp560 (formationSetupOp559 (formationSetupOp558 (formationSetupOp557 (formationSetupOp556 (formationSetupOp555 (formationSetupOp554 (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b) b) b) b) b) b) b) b)

theorem formationSetup_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 550)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 12=formationSetup s b:=by
  rw [show 12=1+11 by decide,runFrom_add,formationSetup_step_550 A tape s b hpc hs hp]
  rw [show 11=1+10 by decide,runFrom_add,formationSetup_step_551 A tape (formationSetupOp550 s b) b rfl hs hp]
  rw [show 10=1+9 by decide,runFrom_add,formationSetup_step_552 A tape (formationSetupOp551 (formationSetupOp550 s b) b) b rfl hs hp]
  rw [show 9=1+8 by decide,runFrom_add,formationSetup_step_553 A tape (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b rfl hs hp]
  rw [show 8=1+7 by decide,runFrom_add,formationSetup_step_554 A tape (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b rfl hs hp]
  rw [show 7=1+6 by decide,runFrom_add,formationSetup_step_555 A tape (formationSetupOp554 (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b) b rfl hs hp]
  rw [show 6=1+5 by decide,runFrom_add,formationSetup_step_556 A tape (formationSetupOp555 (formationSetupOp554 (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b) b) b rfl hs hp]
  rw [show 5=1+4 by decide,runFrom_add,formationSetup_step_557 A tape (formationSetupOp556 (formationSetupOp555 (formationSetupOp554 (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b) b) b) b rfl hs hp]
  rw [show 4=1+3 by decide,runFrom_add,formationSetup_step_558 A tape (formationSetupOp557 (formationSetupOp556 (formationSetupOp555 (formationSetupOp554 (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b) b) b) b) b rfl hs hp]
  rw [show 3=1+2 by decide,runFrom_add,formationSetup_step_559 A tape (formationSetupOp558 (formationSetupOp557 (formationSetupOp556 (formationSetupOp555 (formationSetupOp554 (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b) b) b) b) b) b rfl hs hp]
  rw [show 2=1+1 by decide,runFrom_add,formationSetup_step_560 A tape (formationSetupOp559 (formationSetupOp558 (formationSetupOp557 (formationSetupOp556 (formationSetupOp555 (formationSetupOp554 (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b) b) b) b) b) b) b rfl hs hp]
  exact formationSetup_step_561 A tape (formationSetupOp560 (formationSetupOp559 (formationSetupOp558 (formationSetupOp557 (formationSetupOp556 (formationSetupOp555 (formationSetupOp554 (formationSetupOp553 (formationSetupOp552 (formationSetupOp551 (formationSetupOp550 s b) b) b) b) b) b) b) b) b) b) b) b rfl hs hp

end SchurFormal.MainVM
