module
public import Schur.DescriptorTrace
public section
namespace SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem traceAll_subroutine_fits {P Q:Program} (e:SubroutineEmbedding P Q)
    {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState P) (t:MachineState Q) (h:StateRelation e.toRegisterEmbedding s t)
    (hook:Fin (P.extraLabels+1)) (rows cols:Fin (P.extraNaturals+3)) (wordBits steps:ℕ)
    (active:∀i,i<steps → (runFrom P A tape s i).status=.running →
      e.active (runFrom P A tape s i).pc)
    (fits:traceAll (descriptorFits hook rows cols wordBits cap) A tape s steps):
    traceAll (descriptorFits (e.labels hook) (e.naturals rows) (e.naturals cols) wordBits cap) A tape t steps:=by
  intro i hi
  have relation:=runFrom_subroutine e A tape s t h i (fun j hj=>active j (by omega))
  exact (descriptorFits_relation e.toRegisterEmbedding hook rows cols wordBits cap _ _ relation).2 (fits i hi)

end SchurFormal.Operational
