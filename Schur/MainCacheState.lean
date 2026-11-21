module
public import Schur.MainProgramBasic
public section
namespace SchurFormal.MainVM
open Operational
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2200000
attribute [local instance] Classical.propDecidable

@[expose] noncomputable def parameterCacheBase:ℕ:=familyNaturalCount mainSources+528

theorem cacheTable_address (i:Fin 441):(cacheTable i).val=parameterCacheBase+i.val:=by
  change familyNaturalCount mainSources+512+(16+i.val)=familyNaturalCount mainSources+528+i.val
  omega

@[expose] noncomputable def cacheNaturals (s:MachineState mainProgram) (k:Fin 442)
    (r:Fin (mainShape.extraNaturals+3)):ℕ:=
  if h:parameterCacheBase≤r.val ∧ r.val<parameterCacheBase+k.val then
    s.naturals (mainN ⟨r.val-parameterCacheBase,by have:=k.isLt;omega⟩)
  else s.naturals r

@[expose] noncomputable def cacheState (s:MachineState mainProgram) (k:Fin 442):MachineState mainProgram:=
  {s with pc:=mainPC ⟨6+k.val,by have:=k.isLt;omega⟩,naturals:=cacheNaturals s k}

theorem cacheNaturals_before (s:MachineState mainProgram) (k:Fin 442)
    (r:Fin (mainShape.extraNaturals+3)) (hr:r.val<parameterCacheBase):
    cacheNaturals s k r=s.naturals r:=by
  exact dite_eq_right (by omega)

theorem cacheNaturals_input (s:MachineState mainProgram) (k:Fin 442) (i:Fin 441):
    cacheNaturals s k (mainN ⟨i.val,by have:=i.isLt;omega⟩)=
      s.naturals (mainN ⟨i.val,by have:=i.isLt;omega⟩):=by
  apply cacheNaturals_before
  change i.val<familyNaturalCount mainSources+528
  have:=i.isLt
  omega

theorem cacheNaturals_zero (s:MachineState mainProgram) (k:Fin 442):
    cacheNaturals s k (cacheN 0)=s.naturals (cacheN 0):=by
  apply cacheNaturals_before
  change familyNaturalCount mainSources+512+0<familyNaturalCount mainSources+528
  omega

theorem cacheNaturals_filled (s:MachineState mainProgram) (k:Fin 442) (i:Fin 441)
    (hi:i.val<k.val):
    cacheNaturals s k (cacheTable i)=s.naturals (mainN ⟨i.val,by have:=i.isLt;omega⟩):=by
  unfold cacheNaturals
  have h:parameterCacheBase≤(cacheTable i).val ∧ (cacheTable i).val<parameterCacheBase+k.val:=by
    rw [cacheTable_address]
    omega
  rw [dite_eq_left h]
  congr 2
  apply Fin.ext
  simp only [cacheTable_address]
  omega

theorem cacheNaturals_bound (s:MachineState mainProgram) (k:Fin 442) (M:ℕ)
    (hNat:∀r,s.naturals r≤M):∀r,cacheNaturals s k r≤M:=by
  intro r
  unfold cacheNaturals
  split_ifs <;> exact hNat _

theorem cacheState_zero (s:MachineState mainProgram) (hpc:s.pc=mainPC 6):cacheState s 0=s:=by
  apply main_state_ext
  · exact hpc.symm
  · rfl
  · funext r
    unfold cacheState cacheNaturals
    exact dite_eq_right (by omega)
  · rfl
  · rfl
  · rfl
  · rfl

theorem cacheNaturals_succ (s:MachineState mainProgram) (i:Fin 441):
    cacheNaturals s ⟨i.val+1,by have:=i.isLt;omega⟩=
      Function.update (cacheNaturals s ⟨i.val,by have:=i.isLt;omega⟩)
        (cacheTable i) (s.naturals (mainN ⟨i.val,by have:=i.isLt;omega⟩)):=by
  funext r
  by_cases he:r=cacheTable i
  · subst r
    rw [Function.update_self]
    exact cacheNaturals_filled s _ i (by change i.val < i.val+1;omega)
  · rw [Function.update_of_ne he]
    have hv:r.val≠parameterCacheBase+i.val:=by
      intro hv
      apply he
      apply Fin.ext
      rw [cacheTable_address]
      exact hv
    unfold cacheNaturals
    by_cases h:parameterCacheBase≤r.val ∧ r.val<parameterCacheBase+i.val
    · rw [dite_eq_left (by change parameterCacheBase≤r.val ∧ r.val<parameterCacheBase+(i.val+1);omega),dite_eq_left h]
    · rw [dite_eq_right (by change ¬(parameterCacheBase≤r.val ∧ r.val<parameterCacheBase+(i.val+1));omega),dite_eq_right h]

end SchurFormal.MainVM
