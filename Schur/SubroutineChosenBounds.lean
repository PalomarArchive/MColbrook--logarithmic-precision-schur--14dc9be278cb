module
public import Schur.SubroutineFrame
public section
namespace SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem subroutine_chosen_natural_bounds {P Q : Program} {inputOrder cap : ℕ}
    (e : SubroutineEmbedding P Q) (ret : Fin (P.extraLabels+1)) (base : Fin (P.extraNaturals+3))
    (halt : P.code ret=.halt base) (active : ∀pc,pc≠ret → e.active pc)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (steps M B : ℕ) (hpc : s.pc=e.labels 0)
    (initial : ∀r,s.naturals r≤M) (small : M≤B)
    (finish : let u:=projectState e.toRegisterEmbedding 0 s
      (runFrom P A tape u steps).pc=ret ∧ (runFrom P A tape u steps).status=.running)
    (reset : let u:=projectState e.toRegisterEmbedding 0 s
      ∀r,(runFrom P A tape u steps).naturals r≤M)
    (through : let u:=projectState e.toRegisterEmbedding 0 s
      ∀t,t≤steps → ∀r,(runFrom P A tape u t).naturals r≤B) :
    (∀r,(runFrom Q A tape s steps).naturals r≤M) ∧
      ∀t,t≤steps → ∀r,(runFrom Q A tape s t).naturals r≤B := by
  classical
  let u:=projectState e.toRegisterEmbedding 0 s
  have relation:StateRelation e.toRegisterEmbedding u s:=projectState_relation _ 0 s hpc
  have avoids:=runFrom_prefix_avoids_halt A tape u steps finish.2 ret base halt
  have valid:∀i,i<steps → e.active (runFrom P A tape u i).pc:=fun i hi=>active _ (avoids i hi)
  have sim (t : ℕ) (ht : t≤steps) :
      StateRelation e.toRegisterEmbedding (runFrom P A tape u t) (runFrom Q A tape s t) :=
    runFrom_subroutine e A tape u s relation t (fun i hi _=>valid i (by omega))
  have outside (t : ℕ) (ht : t≤steps) (r : Fin (Q.extraNaturals+3)) (hr : ∀i,e.naturals i≠r) :
      (runFrom Q A tape s t).naturals r=s.naturals r :=
    subroutine_natural_frame e A tape u s relation t (fun i hi=>valid i (by omega)) r hr
  constructor
  · intro r
    by_cases inside:∃i,e.naturals i=r
    · obtain ⟨i,rfl⟩:=inside
      exact ((sim steps le_rfl).2.2.1 i).le.trans (reset i)
    · have hr:∀i,e.naturals i≠r:=by simpa only [not_exists] using inside
      rw [outside steps le_rfl r hr]
      exact initial r
  · intro t ht r
    by_cases inside:∃i,e.naturals i=r
    · obtain ⟨i,rfl⟩:=inside
      exact ((sim t ht).2.2.1 i).le.trans (through t ht i)
    · have hr:∀i,e.naturals i≠r:=by simpa only [not_exists] using inside
      rw [outside t ht r hr]
      exact (initial r).trans small

end SchurFormal.Operational
