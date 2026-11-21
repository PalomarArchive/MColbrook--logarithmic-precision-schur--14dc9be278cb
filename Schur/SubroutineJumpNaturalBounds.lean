module
public import Schur.JumpNaturalBounds
public import Schur.SubroutineReturnBounds
public section
namespace SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem subroutine_jump_natural_bounds {P Q : Program}
    (e : SubroutineEmbedding P Q) (ret : Fin (P.extraLabels+1)) (out : Fin (P.extraNaturals+3))
    (target : Fin (Q.extraLabels+1)) (halt : P.code ret=.halt out)
    (active : ∀pc,pc≠ret → e.active pc) (patched : Q.code (e.labels ret)=.jump target)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState Q) (steps M B : ℕ) (entry : s.pc=e.labels 0)
    (sourcePC : (runFrom P A tape (projectState e.toRegisterEmbedding 0 s) steps).pc=ret)
    (sourceStatus : (runFrom P A tape (projectState e.toRegisterEmbedding 0 s) steps).status=.running)
    (hMB : M≤B) (hNat : ∀r,s.naturals r≤M)
    (reset : ∀r,(runFrom P A tape (projectState e.toRegisterEmbedding 0 s) steps).naturals r≤M)
    (through : ∀u,u≤steps → ∀r,(runFrom P A tape (projectState e.toRegisterEmbedding 0 s) u).naturals r≤B) :
    (∀r,(runFrom Q A tape s (steps+1)).naturals r≤M) ∧
    (∀u,u≤steps+1 → ∀r,(runFrom Q A tape s u).naturals r≤B) := by
  let src:=projectState e.toRegisterEmbedding 0 s
  have avoid:=runFrom_prefix_avoids_halt A tape src steps sourceStatus ret out halt
  have relation:=projectState_relation e.toRegisterEmbedding 0 s entry
  have lift:=runFrom_subroutine e A tape src s relation steps (fun i hi _=>active _ (avoid i hi))
  have callerPC : (runFrom Q A tape s steps).pc=e.labels ret:=lift.1.trans (congrArg e.labels sourcePC)
  have callerStatus : (runFrom Q A tape s steps).status=.running:=lift.2.2.2.2.2.2.trans sourceStatus
  exact jump_return_natural_bounds A tape s steps M B (e.labels ret) target patched callerPC callerStatus hMB
    (subroutine_return_naturals_bound e ret out halt active A tape s steps M entry sourceStatus hNat reset)
    (subroutine_prefix_naturals_bound e ret out halt active A tape s steps B entry sourceStatus
      (fun r=>(hNat r).trans hMB) through)

#print axioms subroutine_jump_natural_bounds
end SchurFormal.Operational
