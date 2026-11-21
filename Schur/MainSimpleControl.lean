module
public import Schur.MainProgramBasic
public section
namespace SchurFormal.MainVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1500000

theorem main_jump_one {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (next:Fin (mainProgram.extraLabels+1))
    (hs:s.status=.running) (hc:mainProgram.code s.pc=.jump next):
    runFrom mainProgram A tape s 1={s with pc:=next}:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hs,hc]

theorem main_halt_one {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (reg:Fin (mainProgram.extraNaturals+3))
    (hs:s.status=.running) (hc:mainProgram.code s.pc=.halt reg):
    runFrom mainProgram A tape s 1={s with status:=.halted (s.naturals reg)}:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hs,hc]

end SchurFormal.MainVM
