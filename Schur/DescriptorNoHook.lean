module
public import Schur.DescriptorTrace
public section
namespace SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem noHook_append {P:Program} {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState P) (hook:Fin (P.extraLabels+1)) (first rest:ℕ)
    (before:∀i,i<first→(runFrom P A tape s i).pc≠hook)
    (after:∀i,i<rest→(runFrom P A tape (runFrom P A tape s first) i).pc≠hook):
    ∀i,i<first+rest→(runFrom P A tape s i).pc≠hook:=by
  intro i hi
  by_cases h:i<first
  · exact before i h
  · have part:=after (i-first) (by omega)
    rw [←runFrom_add,show first+(i-first)=i by omega] at part
    exact part

theorem subroutine_noHook_through_return {P Q:Program}
    (e:SubroutineEmbedding P Q) {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState P) (t:MachineState Q) (rel:StateRelation e.toRegisterEmbedding s t)
    (hook:Fin (Q.extraLabels+1)) (steps:ℕ)
    (miss:∀pc,e.labels pc≠hook)
    (active:∀i,i<steps→(runFrom P A tape s i).status=.running→e.active (runFrom P A tape s i).pc):
    ∀i,i<steps+1→(runFrom Q A tape t i).pc≠hook:=by
  intro i hi
  have relation:=runFrom_subroutine e A tape s t rel i (fun j hj=>active j (by omega))
  rw [relation.1]
  exact miss _

#print axioms noHook_append
#print axioms subroutine_noHook_through_return
end SchurFormal.Operational
