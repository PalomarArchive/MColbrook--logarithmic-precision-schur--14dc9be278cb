module
public import Schur.ScalarSubroutineCall

public section
namespace SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

theorem subroutine_prefix_naturals_bound {P Q : Program}
    (e : SubroutineEmbedding P Q)
    (ret : Fin (P.extraLabels+1)) (out : Fin (P.extraNaturals+3))
    (hhalt : P.code ret = .halt out)
    (hactive : ∀ pc,pc≠ret → e.active pc)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState Q) (steps M : ℕ) (hpc : s.pc=e.labels 0)
    (hfinish :
      (runFrom P A tape (projectState e.toRegisterEmbedding 0 s) steps).status=.running)
    (hinit : ∀r,s.naturals r≤M)
    (hbound : ∀t≤steps,∀r,
      (runFrom P A tape (projectState e.toRegisterEmbedding 0 s) t).naturals r≤M) :
    ∀t≤steps,∀r,(runFrom Q A tape s t).naturals r≤M := by
  let src := projectState e.toRegisterEmbedding 0 s
  have hrel : StateRelation e.toRegisterEmbedding src s :=
    projectState_relation e.toRegisterEmbedding 0 s hpc
  have ha : ∀i<steps,e.active (runFrom P A tape src i).pc := by
    intro i hi
    exact hactive _ (runFrom_prefix_avoids_halt A tape src steps
      hfinish ret out hhalt i hi)
  intro t ht r
  by_cases hr : ∃j,e.naturals j=r
  · obtain ⟨j,rfl⟩ := hr
    have he := runFrom_subroutine e A tape src s hrel t
      (fun i hi _ => ha i (by omega))
    exact (he.2.2.1 j).trans_le (hbound t ht j)
  · have hf := subroutine_natural_frame e A tape src s hrel t
      (fun i hi => ha i (by omega)) r (by
        intro j hj
        exact hr ⟨j,hj⟩)
    rw [hf]
    exact hinit r

theorem runFrom_halt_naturals {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (out : Fin (P.extraNaturals+3))
    (hcode : P.code s.pc=.halt out) (t : ℕ) :
    (runFrom P A tape s t).naturals=s.naturals := by
  have hstop : ∀t,(runFrom P A tape {s with status:=.halted (s.naturals out)} t)=
      {s with status:=.halted (s.naturals out)} := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => simpa [runFrom,ih,transition]
  cases hs:s.status with
  | running =>
    cases t with
    | zero => rfl
    | succ t =>
      rw [show t+1=1+t by omega,runFrom_add]
      simp only [runFrom,transition,hs,hcode]
      rw [hstop]
  | fault =>
    have hstay : ∀t,runFrom P A tape s t=s := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => simpa [runFrom,ih,transition,hs]
    rw [hstay]
  | halted base =>
    have hstay : ∀t,runFrom P A tape s t=s := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih => simpa [runFrom,ih,transition,hs]
    rw [hstay]

#print axioms subroutine_prefix_naturals_bound
#print axioms runFrom_halt_naturals
end SchurFormal.Operational
