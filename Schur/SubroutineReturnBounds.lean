module
public import Schur.NativeSubroutineBounds
public section
namespace SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem subroutine_return_naturals_bound {P Q : Program}
    (e : SubroutineEmbedding P Q)
    (ret : Fin (P.extraLabels+1)) (out : Fin (P.extraNaturals+3))
    (hhalt : P.code ret=.halt out)
    (hactive : ∀ pc,pc≠ret → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (steps M : ℕ) (hpc : s.pc=e.labels 0)
    (hfinish :
      (runFrom P A tape (projectState e.toRegisterEmbedding 0 s) steps).status=.running)
    (hinit : ∀r,s.naturals r≤M)
    (hbound : ∀r,
      (runFrom P A tape (projectState e.toRegisterEmbedding 0 s) steps).naturals r≤M) :
    ∀r,(runFrom Q A tape s steps).naturals r≤M := by
  let src:=projectState e.toRegisterEmbedding 0 s
  have hrel:StateRelation e.toRegisterEmbedding src s:=
    projectState_relation e.toRegisterEmbedding 0 s hpc
  have ha:∀i<steps,e.active (runFrom P A tape src i).pc:=by
    intro i hi
    exact hactive _ (runFrom_prefix_avoids_halt A tape src steps
      hfinish ret out hhalt i hi)
  intro r
  by_cases hr:∃j,e.naturals j=r
  · obtain ⟨j,rfl⟩:=hr
    have he:=runFrom_subroutine e A tape src s hrel steps
      (fun i hi _=>ha i hi)
    exact (he.2.2.1 j).trans_le (hbound j)
  · have hf:=subroutine_natural_frame e A tape src s hrel steps
      (fun i hi=>ha i hi) r (by intro j hj;exact hr ⟨j,hj⟩)
    rw [hf]
    exact hinit r

end SchurFormal.Operational
