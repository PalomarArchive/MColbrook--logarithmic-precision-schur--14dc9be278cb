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

private theorem natural_equal_step {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool) (s : MachineState P)
    {x y : Fin (P.extraNaturals + 3)} {yes no : Fin (P.extraLabels + 1)}
    (running : s.status = .running) (code : P.code s.pc = .naturalEqual x y yes no) :
    runFrom P A tape s 1 =
      {s with pc := if s.naturals x = s.naturals y then yes else no} := by
  simp only [runFrom, transition, running, code]

private theorem formation_branch_step {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool) (s : MachineState mainProgram)
    (running : s.status = .running) :
    runFrom mainProgram A tape {s with pc := mainPC 620} 1 =
      {s with pc := if s.naturals (mainN 143) = s.naturals (cacheN 0)
                    then mainPC 621 else mainPC 940} :=
  natural_equal_step A tape {s with pc := mainPC 620} running main_code_620

theorem main_formation_normal_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState mainProgram)
    (hpc:s.pc=mainEmbedding_6.labels 900) (hs:s.status=.running)
    (zero:s.naturals (cacheN 0)=0) (flag:s.naturals (mainN 143)=0):
    runFrom mainProgram A tape s 2=mainFormationNormal s:=by
  rw [show 2=1+1 by decide,runFrom_add,main_formation_return_step A tape s hpc hs]
  rw [formation_branch_step A tape s hs, ite_eq_left (flag.trans zero.symm)]
  rfl

theorem main_formation_exception_steps {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState mainProgram)
    (hpc:s.pc=mainEmbedding_6.labels 900) (hs:s.status=.running)
    (zero:s.naturals (cacheN 0)=0) (flag:s.naturals (mainN 143)≠0):
    runFrom mainProgram A tape s 3=mainFormationException s:=by
  rw [show 3=1+2 by decide,runFrom_add,main_formation_return_step A tape s hpc hs]
  have different : s.naturals (mainN 143) ≠ s.naturals (cacheN 0) := by
    simpa only [zero] using flag
  rw [show 2 = 1 + 1 by decide, runFrom_add, formation_branch_step A tape s hs,
    ite_eq_right different,
    main_halt_one A tape {s with pc := mainPC 940} (cacheN 0) hs main_code_940]
  simp only [mainFormationException, zero]

end SchurFormal.MainVM
