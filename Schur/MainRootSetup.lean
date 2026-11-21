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

@[expose] noncomputable def rootSetupOp680 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=s.reals (mainR 9)
  let vv:=Function.update s.reals (cacheR 6) value
  {s with pc:=mainPC 681,reals:=vv}

theorem rootSetup_step_680 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 680)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=rootSetupOp680 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_680,rootSetupOp680,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def rootSetupOp681 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=s.reals (mainR 10)
  let vv:=Function.update s.reals (cacheR 7) value
  {s with pc:=mainPC 682,reals:=vv}

theorem rootSetup_step_681 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 681)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=rootSetupOp681 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_681,rootSetupOp681,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def rootSetupOp682 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=naturalOperation .add (s.naturals (cacheTable 0)) (s.naturals (cacheN 0))
  let vv:=Function.update s.naturals (mainN 32) value
  {s with pc:=mainPC 683,naturals:=vv}

theorem rootSetup_step_682 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 682)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=rootSetupOp682 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_682,rootSetupOp682,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def rootSetupOp683 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=naturalOperation .add (s.naturals (heapBaseRegister 3)) (s.naturals (cacheN 0))
  let vv:=Function.update s.naturals (mainN 33) value
  {s with pc:=mainPC 684,naturals:=vv}

theorem rootSetup_step_683 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 683)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=rootSetupOp683 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_683,rootSetupOp683,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def rootSetupOp684 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=naturalOperation .add (s.naturals (heapBaseRegister 13)) (s.naturals (cacheN 0))
  let vv:=Function.update s.naturals (mainN 34) value
  {s with pc:=mainPC 685,naturals:=vv}

theorem rootSetup_step_684 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 684)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=rootSetupOp684 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_684,rootSetupOp684,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def rootSetupOp685 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=naturalOperation .add (s.naturals (heapBaseRegister 12)) (s.naturals (cacheN 0))
  let vv:=Function.update s.naturals (mainN 35) value
  {s with pc:=mainPC 686,naturals:=vv}

theorem rootSetup_step_685 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 685)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=rootSetupOp685 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_685,rootSetupOp685,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def rootSetupOp686 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=s.reals (cacheR 6)
  let vv:=Function.update s.reals (mainR 4) value
  {s with pc:=mainPC 687,reals:=vv}

theorem rootSetup_step_686 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 686)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=rootSetupOp686 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_686,rootSetupOp686,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def rootSetupOp687 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=s.reals (cacheR 7)
  let vv:=Function.update s.reals (mainR 5) value
  {s with pc:=mainPC 688,reals:=vv}

theorem rootSetup_step_687 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 687)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=rootSetupOp687 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_687,rootSetupOp687,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def rootSetupOp688 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=roundBits b 1
  let vv:=Function.update s.reals (mainR 0) value
  {s with pc:=mainPC 689,reals:=vv}

theorem rootSetup_step_688 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 688)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=rootSetupOp688 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_688,rootSetupOp688,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def rootSetupOp689 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=naturalOperation .add (s.naturals (heapBaseRegister 13)) (s.naturals (cacheTable 0))
  let vv:=Function.update s.naturals (mainN 45) value
  {s with pc:=mainPC 690,naturals:=vv}

theorem rootSetup_step_689 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 689)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=rootSetupOp689 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_689,rootSetupOp689,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def rootSetupOp690 (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=
  let value:=s.reals (mainR 0)
  let vv:=Function.update s.memory (s.naturals (mainN 45)) value
  {s with pc:=mainEntry 8,memory:=vv}

theorem rootSetup_step_690 {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 690)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 1=rootSetupOp690 s b:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_690,rootSetupOp690,
    main_literal_zero,main_literal_one,main_literal_two]

@[expose] noncomputable def rootSetup (s:MachineState mainProgram) (b:ℕ):MachineState mainProgram:=(rootSetupOp690 (rootSetupOp689 (rootSetupOp688 (rootSetupOp687 (rootSetupOp686 (rootSetupOp685 (rootSetupOp684 (rootSetupOp683 (rootSetupOp682 (rootSetupOp681 (rootSetupOp680 s b) b) b) b) b) b) b) b) b) b) b)

theorem rootSetup_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hpc:s.pc=mainPC 680)
    (hs:s.status=.running) (hp:s.precision=some b):
    runFrom mainProgram A tape s 11=rootSetup s b:=by
  rw [show 11=1+10 by decide,runFrom_add,rootSetup_step_680 A tape s b hpc hs hp]
  rw [show 10=1+9 by decide,runFrom_add,rootSetup_step_681 A tape (rootSetupOp680 s b) b rfl hs hp]
  rw [show 9=1+8 by decide,runFrom_add,rootSetup_step_682 A tape (rootSetupOp681 (rootSetupOp680 s b) b) b rfl hs hp]
  rw [show 8=1+7 by decide,runFrom_add,rootSetup_step_683 A tape (rootSetupOp682 (rootSetupOp681 (rootSetupOp680 s b) b) b) b rfl hs hp]
  rw [show 7=1+6 by decide,runFrom_add,rootSetup_step_684 A tape (rootSetupOp683 (rootSetupOp682 (rootSetupOp681 (rootSetupOp680 s b) b) b) b) b rfl hs hp]
  rw [show 6=1+5 by decide,runFrom_add,rootSetup_step_685 A tape (rootSetupOp684 (rootSetupOp683 (rootSetupOp682 (rootSetupOp681 (rootSetupOp680 s b) b) b) b) b) b rfl hs hp]
  rw [show 5=1+4 by decide,runFrom_add,rootSetup_step_686 A tape (rootSetupOp685 (rootSetupOp684 (rootSetupOp683 (rootSetupOp682 (rootSetupOp681 (rootSetupOp680 s b) b) b) b) b) b) b rfl hs hp]
  rw [show 4=1+3 by decide,runFrom_add,rootSetup_step_687 A tape (rootSetupOp686 (rootSetupOp685 (rootSetupOp684 (rootSetupOp683 (rootSetupOp682 (rootSetupOp681 (rootSetupOp680 s b) b) b) b) b) b) b) b rfl hs hp]
  rw [show 3=1+2 by decide,runFrom_add,rootSetup_step_688 A tape (rootSetupOp687 (rootSetupOp686 (rootSetupOp685 (rootSetupOp684 (rootSetupOp683 (rootSetupOp682 (rootSetupOp681 (rootSetupOp680 s b) b) b) b) b) b) b) b) b rfl hs hp]
  rw [show 2=1+1 by decide,runFrom_add,rootSetup_step_689 A tape (rootSetupOp688 (rootSetupOp687 (rootSetupOp686 (rootSetupOp685 (rootSetupOp684 (rootSetupOp683 (rootSetupOp682 (rootSetupOp681 (rootSetupOp680 s b) b) b) b) b) b) b) b) b) b rfl hs hp]
  exact rootSetup_step_690 A tape (rootSetupOp689 (rootSetupOp688 (rootSetupOp687 (rootSetupOp686 (rootSetupOp685 (rootSetupOp684 (rootSetupOp683 (rootSetupOp682 (rootSetupOp681 (rootSetupOp680 s b) b) b) b) b) b) b) b) b) b) b rfl hs hp

end SchurFormal.MainVM
