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

@[expose] noncomputable def finalOutputSetupOp851 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=naturalOperation .add (s.naturals (cacheTable 0)) (s.naturals (cacheN 0))
  let vv:=Function.update s.naturals (mainN 32) value
  {s with pc:=mainPC 852,naturals:=vv}

theorem finalOutputSetup_step_851 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 851)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=finalOutputSetupOp851 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_851,finalOutputSetupOp851,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def finalOutputSetupOp852 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=naturalOperation .add (s.naturals (cacheN 1)) (s.naturals (cacheN 0))
  let vv:=Function.update s.naturals (mainN 33) value
  {s with pc:=mainPC 853,naturals:=vv}

theorem finalOutputSetup_step_852 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 852)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=finalOutputSetupOp852 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_852,finalOutputSetupOp852,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def finalOutputSetupOp853 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=naturalOperation .add (s.naturals (mainN 54)) (s.naturals (cacheN 0))
  let vv:=Function.update s.naturals (mainN 34) value
  {s with pc:=mainPC 854,naturals:=vv}

theorem finalOutputSetup_step_853 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 853)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=finalOutputSetupOp853 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_853,finalOutputSetupOp853,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def finalOutputSetupOp854 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=naturalOperation .add (s.naturals (mainN 9)) (s.naturals (cacheN 0))
  let vv:=Function.update s.naturals (mainN 35) value
  {s with pc:=mainPC 855,naturals:=vv}

theorem finalOutputSetup_step_854 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 854)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=finalOutputSetupOp854 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_854,finalOutputSetupOp854,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def finalOutputSetupOp855 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=naturalOperation .add (s.naturals (heapBaseRegister 16)) (s.naturals (cacheN 0))
  let vv:=Function.update s.naturals (mainN 36) value
  {s with pc:=mainEntry 10,naturals:=vv}

theorem finalOutputSetup_step_855 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 855)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=finalOutputSetupOp855 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_855,finalOutputSetupOp855,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def finalOutputSetup (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=(finalOutputSetupOp855 (finalOutputSetupOp854 (finalOutputSetupOp853 (finalOutputSetupOp852 (finalOutputSetupOp851 s b) b) b) b) b)

theorem finalOutputSetup_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 851)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 5=finalOutputSetup s b:=by
  rw [show 5=1+4 by decide,runFrom_add,finalOutputSetup_step_851 A tape s b hpc hs hp]
  rw [show 4=1+3 by decide,runFrom_add,finalOutputSetup_step_852 A tape (finalOutputSetupOp851 s b) b rfl hs hp]
  rw [show 3=1+2 by decide,runFrom_add,finalOutputSetup_step_853 A tape (finalOutputSetupOp852 (finalOutputSetupOp851 s b) b) b rfl hs hp]
  rw [show 2=1+1 by decide,runFrom_add,finalOutputSetup_step_854 A tape (finalOutputSetupOp853 (finalOutputSetupOp852 (finalOutputSetupOp851 s b) b) b) b rfl hs hp]
  exact finalOutputSetup_step_855 A tape (finalOutputSetupOp854 (finalOutputSetupOp853 (finalOutputSetupOp852 (finalOutputSetupOp851 s b) b) b) b) b rfl hs hp

end SchurFormal.MainVM
