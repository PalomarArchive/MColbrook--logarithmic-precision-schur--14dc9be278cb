module
public import Schur.SamplerMatrixConditionalCap
public import Schur.ActiveReturnUnique
public section
namespace SchurFormal.SamplerMatrixVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem matrix_entry_success_reservation_fit {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState matrixProgram) (used count entryCap steps:ℕ)
    (hpc:s.pc=0) (hs:s.status=.running)
    (hc:s.naturals 6=count) (hu:s.naturals 8=used) (hE:s.naturals 9=entryCap)
    (hReturn:(runFrom matrixProgram A tape s steps).pc=449)
    (hStatus:(runFrom matrixProgram A tape s steps).status=.running)
    (hFlag:(runFrom matrixProgram A tape s steps).naturals 15=0) : used+count≤entryCap := by
  by_contra bad
  let u:=initialized s
  have init:=initialize_steps A tape s hpc hs
  have reserve:u.naturals 16=used+count:=by simp [u,initialized,hu,hc]
  have entry:u.naturals 9=entryCap:=by simp [u,initialized,hE]
  have guard:=guard_rejected_steps A tape u rfl hs (by rw [entry,reserve];omega)
  have execution:runFrom matrixProgram A tape s 8=rejected u:=by
    rw [show (8:ℕ)=6+2 by decide,runFrom_add,init,guard]
  have pc8:(runFrom matrixProgram A tape s 8).pc=449:=by rw [execution];rfl
  have status8:(runFrom matrixProgram A tape s 8).status=.running:=by rw [execution];exact hs
  have equal:=active_return_time_unique A tape s 449 0 matrix_program_return 8 steps pc8 status8 hReturn hStatus
  have flag8:(runFrom matrixProgram A tape s 8).naturals 15=1:=by rw [execution];simp [rejected]
  rw [equal] at flag8
  omega

#print axioms matrix_entry_success_reservation_fit
end SchurFormal.SamplerMatrixVM
