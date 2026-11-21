module
public import Schur.InverseSolveBounds
public import Schur.SubroutineReturnBounds
public import Schur.ActiveReturnUnique
public section
namespace SchurFormal.Operational
open SchurFormal.InverseSolveVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem linked_inverse_solve_natural_bounds {Q : Program}
    (e : SubroutineEmbedding solveProgram Q) (hactive : ∀ pc,pc≠300 → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState Q) (b width rbase ubase xbase M steps : ℕ)
    (hpc : s.pc=e.labels 0) (hs : s.status=.running) (hp : s.precision=some b)
    (hw : s.naturals (e.naturals 32)=width) (hr : s.naturals (e.naturals 33)=rbase)
    (hu : s.naturals (e.naturals 34)=ubase) (hx : s.naturals (e.naturals 35)=xbase)
    (hM : 2≤M) (hNat : ∀ a,s.naturals a≤M)
    (hR : rbase+2*width*width≤M) (hU : ubase+2*width*width≤M) (hX : xbase+2*width*width≤M)
    (hReturn : (runFrom solveProgram A tape (projectState e.toRegisterEmbedding 0 s) steps).pc=300)
    (hStatus : (runFrom solveProgram A tape (projectState e.toRegisterEmbedding 0 s) steps).status=.running) :
    (∀ t,t≤steps → ∀ r,(runFrom Q A tape s t).naturals r≤M^(2^24)) ∧
      ∀ r,(runFrom Q A tape s steps).naturals r≤M := by
  let src:=projectState e.toRegisterEmbedding 0 s
  obtain ⟨chosen,hchosen,pc,status,finish,through⟩:=solve_entry_natural_bounds A tape src b width rbase ubase xbase M
    rfl hs hp hw hr hu hx hM (fun r=>hNat (e.naturals r)) hR hU hX
  have eq:=active_return_time_unique A tape src 300 0 solve_code_300 chosen steps pc status hReturn hStatus
  subst chosen
  constructor
  · apply subroutine_prefix_naturals_bound e 300 0 solve_code_300 hactive A tape s steps
      (M^(2^24)) hpc hStatus
    · exact fun r=>(hNat r).trans (Nat.le_self_pow (by decide) M)
    · exact through
  · exact subroutine_return_naturals_bound e 300 0 solve_code_300 hactive A tape s steps M hpc hStatus hNat finish

end SchurFormal.Operational
