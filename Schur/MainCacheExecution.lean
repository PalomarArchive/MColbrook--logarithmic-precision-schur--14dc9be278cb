module
public import Schur.MainCacheState
public section
namespace SchurFormal.MainVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

theorem cacheState_step {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (i:Fin 441)
    (hs:s.status=.running) (hz:s.naturals (cacheN 0)=0):
    transition mainProgram A tape (cacheState s ⟨i.val,by have:=i.isLt;omega⟩)=
      cacheState s ⟨i.val+1,by have:=i.isLt;omega⟩:=by
  have hc:=main_cache_instruction i
  have hread:=cacheNaturals_input s ⟨i.val,by have:=i.isLt;omega⟩ i
  have hzero:=cacheNaturals_zero s ⟨i.val,by have:=i.isLt;omega⟩
  have hnext:=cacheNaturals_succ s i
  apply main_state_ext
  · simp only [transition,cacheState,hs,hc,hread,hzero,hz,naturalOperation]
    apply Fin.ext
    change 7+i.val=6+(i.val+1)
    omega
  · simp [transition,cacheState,hs,hc]
  · simpa [transition,cacheState,hs,hc,hread,hzero,hz,naturalOperation] using hnext.symm
  · simp [transition,cacheState,hs,hc]
  · simp [transition,cacheState,hs,hc]
  · simp [transition,cacheState,hs,hc]
  · simp [transition,cacheState,hs,hc]

theorem cacheState_run {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (k:ℕ) (hk:k≤441)
    (hpc:s.pc=mainPC 6) (hs:s.status=.running) (hz:s.naturals (cacheN 0)=0):
    runFrom mainProgram A tape s k=cacheState s ⟨k,by omega⟩:=by
  induction k with
  | zero=>exact (cacheState_zero s hpc).symm
  | succ k ih=>
    change transition mainProgram A tape (runFrom mainProgram A tape s k)=_
    rw [ih (by omega)]
    exact cacheState_step A tape s ⟨k,by omega⟩ hs hz

theorem main_cache_entry {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (hpc:s.pc=mainPC 6) (hs:s.status=.running)
    (hz:s.naturals (cacheN 0)=0):
    let out:=runFrom mainProgram A tape s 441
    out.pc=mainPC 447 ∧ out.status=.running ∧ out.precision=s.precision ∧
      out.memory=s.memory ∧ out.usedBits=s.usedBits ∧ out.reals=s.reals ∧
      (∀i:Fin 441,out.naturals (cacheTable i)=s.naturals (mainN ⟨i.val,by have:=i.isLt;omega⟩)) ∧
      out.naturals (cacheN 0)=0:=by
  rw [cacheState_run A tape s 441 le_rfl hpc hs hz]
  refine ⟨rfl,hs,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro i
    exact cacheNaturals_filled s _ i i.isLt
  · exact (cacheNaturals_zero s (441:Fin 442)).trans hz

theorem main_cache_natural_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (M:ℕ) (hpc:s.pc=mainPC 6) (hs:s.status=.running)
    (hz:s.naturals (cacheN 0)=0) (hNat:∀r,s.naturals r≤M):
    ∀t,t≤441 → ∀r,(runFrom mainProgram A tape s t).naturals r≤M:=by
  intro t ht r
  rw [cacheState_run A tape s t ht hpc hs hz]
  exact cacheNaturals_bound s _ M hNat r

end SchurFormal.MainVM
