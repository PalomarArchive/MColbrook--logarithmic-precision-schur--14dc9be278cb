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

@[expose] noncomputable def gridSetupOp621 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=naturalOperation .add (s.naturals (mainN 137)) (s.naturals (cacheN 0))
  let vv:=Function.update s.naturals (cacheN 600) value
  {s with pc:=mainPC 622,naturals:=vv}

theorem gridSetup_step_621 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 621)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=gridSetupOp621 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_621,gridSetupOp621,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def gridSetupOp622 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=naturalOperation .add (s.naturals (cacheTable 94)) (s.naturals (cacheN 0))
  let vv:=Function.update s.naturals (mainN 16) value
  {s with pc:=mainPC 623,naturals:=vv}

theorem gridSetup_step_622 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 622)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=gridSetupOp622 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_622,gridSetupOp622,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def gridSetupOp623 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=s.reals (cacheR 1)
  let vv:=Function.update s.reals (mainR 8) value
  {s with pc:=mainEntry 7,reals:=vv}

theorem gridSetup_step_623 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 623)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=gridSetupOp623 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_623,gridSetupOp623,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def gridSetup (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=(gridSetupOp623 (gridSetupOp622 (gridSetupOp621 s b) b) b)

theorem gridSetup_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 621)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 3=gridSetup s b:=by
  rw [show 3=1+2 by decide,runFrom_add,gridSetup_step_621 A tape s b hpc hs hp]
  rw [show 2=1+1 by decide,runFrom_add,gridSetup_step_622 A tape (gridSetupOp621 s b) b rfl hs hp]
  exact gridSetup_step_623 A tape (gridSetupOp622 (gridSetupOp621 s b) b) b rfl hs hp

end SchurFormal.MainVM
