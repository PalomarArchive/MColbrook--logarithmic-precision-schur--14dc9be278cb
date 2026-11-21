module
public import Schur.MainFormationRunSetup
public import Schur.MainSimpleControl
public section
namespace SchurFormal.MainVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

@[expose] noncomputable def mainFormationNormal (s:MachineState mainProgram):MachineState mainProgram:=
  {s with pc:=mainPC 621}
@[expose] noncomputable def mainFormationException (s:MachineState mainProgram):MachineState mainProgram:=
  {s with pc:=mainPC 940,status:=.halted 0}

theorem main_formation_return_step {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState mainProgram)
    (hpc:s.pc=mainEmbedding_6.labels 900) (hs:s.status=.running):
    runFrom mainProgram A tape s 1={s with pc:=mainPC 620}:=by
  apply main_jump_one A tape s (mainPC 620) hs
  rw [hpc]
  exact main_return_code_6

theorem main_formation_normal_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState mainProgram)
    (hpc:s.pc=mainEmbedding_6.labels 900) (hs:s.status=.running)
    (zero:s.naturals (cacheN 0)=0) (flag:s.naturals (mainN 143)=0):
    runFrom mainProgram A tape s 2=mainFormationNormal s:=by
  rw [show 2=1+1 by decide,runFrom_add,main_formation_return_step A tape s hpc hs]
  apply main_state_ext
  all_goals simp [runFrom,transition,hs,main_code_620,zero,flag,mainFormationNormal]

theorem main_formation_exception_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState mainProgram)
    (hpc:s.pc=mainEmbedding_6.labels 900) (hs:s.status=.running)
    (zero:s.naturals (cacheN 0)=0) (flag:s.naturals (mainN 143)≠0):
    runFrom mainProgram A tape s 3=mainFormationException s:=by
  rw [show 3=1+2 by decide,runFrom_add,main_formation_return_step A tape s hpc hs]
  apply main_state_ext
  all_goals simp [runFrom,transition,hs,main_code_620,main_code_940,zero,flag,mainFormationException]

end SchurFormal.MainVM
