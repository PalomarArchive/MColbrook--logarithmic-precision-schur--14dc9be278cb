module
public import Schur.ProgramEmbedding
public import Schur.ExecutionComposition
public section
namespace SchurFormal.Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

@[expose] noncomputable def descriptorCharge {P:Program}
    (hook:Fin (P.extraLabels+1)) (rows cols:Fin (P.extraNaturals+3)) (s:MachineState P):ℕ:=
  if s.status=.running ∧ s.pc=hook then s.naturals rows*s.naturals cols else 0

@[expose] noncomputable def traceSum {P:Program} {n cap:ℕ}
    (charge:MachineState P→ℕ) (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState P) (steps:ℕ):ℕ:=
  ∑i∈Finset.range steps,charge (runFrom P A tape s i)

@[expose] def descriptorFits {P:Program}
    (hook:Fin (P.extraLabels+1)) (rows cols:Fin (P.extraNaturals+3))
    (wordBits cap:ℕ) (s:MachineState P):Prop:=
  s.status=.running → s.pc=hook → s.usedBits+wordBits*(s.naturals rows*s.naturals cols)≤cap

@[expose] noncomputable def traceAll {P:Program} {n cap:ℕ}
    (property:MachineState P→Prop) (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState P) (steps:ℕ):Prop:=
  ∀i,i<steps → property (runFrom P A tape s i)

theorem traceAll_add {P:Program} {n cap:ℕ}
    (property:MachineState P→Prop) (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState P) (first rest:ℕ)
    (before:traceAll property A tape s first)
    (after:traceAll property A tape (runFrom P A tape s first) rest):
    traceAll property A tape s (first+rest):=by
  intro i hi
  by_cases h:i<first
  · exact before i h
  · have part:=after (i-first) (by omega)
    rw [←runFrom_add,show first+(i-first)=i by omega] at part
    exact part

theorem descriptorFits_relation {P Q:Program} (e:RegisterEmbedding P Q)
    (hook:Fin (P.extraLabels+1)) (rows cols:Fin (P.extraNaturals+3))
    (wordBits cap:ℕ) (s:MachineState P) (t:MachineState Q) (h:StateRelation e s t):
    descriptorFits (e.labels hook) (e.naturals rows) (e.naturals cols) wordBits cap t ↔
      descriptorFits hook rows cols wordBits cap s:=by
  simp only [descriptorFits,h.1,h.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2,e.labels.injective.eq_iff]

theorem traceSum_eq_fin {P:Program} {n cap:ℕ}
    (charge:MachineState P→ℕ) (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState P) (steps:ℕ):
    traceSum charge A tape s steps=∑i:Fin steps,charge (runFrom P A tape s i.val):=by
  exact Finset.sum_range _

theorem traceSum_add {P:Program} {n cap:ℕ}
    (charge:MachineState P→ℕ) (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState P) (first rest:ℕ):
    traceSum charge A tape s (first+rest)=traceSum charge A tape s first+
      traceSum charge A tape (runFrom P A tape s first) rest:=by
  unfold traceSum
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [runFrom_add]

theorem traceSum_zero_at {P:Program} {n cap:ℕ}
    (charge:MachineState P→ℕ) (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState P) (steps:ℕ) (zero:traceSum charge A tape s steps=0)
    (i:ℕ) (hi:i<steps):charge (runFrom P A tape s i)=0:=by
  have bounded:charge (runFrom P A tape s i)≤traceSum charge A tape s steps:=by
    unfold traceSum
    exact Finset.single_le_sum (f:=fun j:ℕ=>charge (runFrom P A tape s j))
      (fun _ _=>Nat.zero_le _) (Finset.mem_range.mpr hi)
  exact Nat.eq_zero_of_le_zero (bounded.trans_eq zero)

theorem traceSum_zero_of_no_hook {P:Program} {n cap:ℕ}
    (hook:Fin (P.extraLabels+1)) (rows cols:Fin (P.extraNaturals+3))
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState P) (steps:ℕ)
    (avoid:∀i,i<steps → (runFrom P A tape s i).pc≠hook):
    traceSum (descriptorCharge hook rows cols) A tape s steps=0:=by
  apply Finset.sum_eq_zero
  intro i hi
  simp only [descriptorCharge]
  rw [if_neg (by intro h;exact avoid i (Finset.mem_range.mp hi) h.2)]

theorem traceAll_fits_of_no_hook {P:Program} {n cap:ℕ}
    (hook:Fin (P.extraLabels+1)) (rows cols:Fin (P.extraNaturals+3)) (wordBits:ℕ)
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool) (s:MachineState P) (steps:ℕ)
    (avoid:∀i,i<steps → (runFrom P A tape s i).pc≠hook):
    traceAll (descriptorFits hook rows cols wordBits cap) A tape s steps:=by
  intro i hi _ pc
  exact False.elim (avoid i hi pc)

theorem descriptorCharge_relation {P Q:Program} (e:RegisterEmbedding P Q)
    (hook:Fin (P.extraLabels+1)) (rows cols:Fin (P.extraNaturals+3))
    (s:MachineState P) (t:MachineState Q) (h:StateRelation e s t):
    descriptorCharge (e.labels hook) (e.naturals rows) (e.naturals cols) t=
      descriptorCharge hook rows cols s:=by
  simp only [descriptorCharge,h.1,h.2.2.1,h.2.2.2.2.2.2,e.labels.injective.eq_iff]

theorem traceSum_subroutine {P Q:Program} (e:SubroutineEmbedding P Q)
    {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState P) (t:MachineState Q) (h:StateRelation e.toRegisterEmbedding s t)
    (hook:Fin (P.extraLabels+1)) (rows cols:Fin (P.extraNaturals+3)) (steps:ℕ)
    (active:∀i,i<steps → (runFrom P A tape s i).status=.running →
      e.active (runFrom P A tape s i).pc):
    traceSum (descriptorCharge (e.labels hook) (e.naturals rows) (e.naturals cols)) A tape t steps=
      traceSum (descriptorCharge hook rows cols) A tape s steps:=by
  apply Finset.sum_congr rfl
  intro i hi
  exact descriptorCharge_relation e.toRegisterEmbedding hook rows cols _ _
    (runFrom_subroutine e A tape s t h i (fun j hj=>active j (by have :=Finset.mem_range.mp hi;omega)))

theorem traceSum_subroutine_misses {P Q:Program} (e:SubroutineEmbedding P Q)
    {n cap:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState P) (t:MachineState Q) (h:StateRelation e.toRegisterEmbedding s t)
    (hook:Fin (Q.extraLabels+1)) (rows cols:Fin (Q.extraNaturals+3)) (steps:ℕ)
    (miss:∀pc,e.labels pc≠hook)
    (active:∀i,i<steps → (runFrom P A tape s i).status=.running →
      e.active (runFrom P A tape s i).pc):
    traceSum (descriptorCharge hook rows cols) A tape t steps=0:=by
  apply traceSum_zero_of_no_hook hook rows cols A tape t steps
  intro i hi
  have relation:=runFrom_subroutine e A tape s t h i (fun j hj=>active j (by omega))
  rw [relation.1]
  exact miss _

end SchurFormal.Operational
