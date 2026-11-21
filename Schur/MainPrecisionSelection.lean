module
public import Schur.MainCacheExecution
public import Schur.NativeSchedulePrecision
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000

theorem main_cache_prepare_input (s:MachineState mainProgram) (i:Fin 441):
    (mainCachePrepare s).naturals (mainN ⟨i.val,by have:=i.isLt;omega⟩)=
      s.naturals (mainN ⟨i.val,by have:=i.isLt;omega⟩):=by
  have hne (j:Fin 1024):cacheN j≠mainN ⟨i.val,by have:=i.isLt;omega⟩:=by
    intro he
    have hv:=congrArg Fin.val he
    change familyNaturalCount mainSources+512+j.val=i.val at hv
    have:=i.isLt
    omega
  simp [mainCachePrepare,Ne.symm (hne 0),Ne.symm (hne 1),Ne.symm (hne 2),Ne.symm (hne 3),Ne.symm (hne 4)]

theorem main_cache_prepare_controls (s:MachineState mainProgram):
    (mainCachePrepare s).naturals (cacheN 0)=0 ∧
      (mainCachePrepare s).naturals (cacheN 1)=1 ∧
      (mainCachePrepare s).naturals (cacheN 2)=2 ∧
      (mainCachePrepare s).naturals (cacheN 3)=4 ∧
      (mainCachePrepare s).naturals (cacheN 4)=8:=by
  simp [mainCachePrepare,Function.update_apply,cacheN_injective.eq_iff]

theorem main_select_precision {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (b:ℕ) (hb:2≤b)
    (hpc:s.pc=mainPC 447) (hs:s.status=.running) (hp:s.precision=none)
    (hvalue:s.naturals (cacheTable 359)=b):
    runFrom mainProgram A tape s 1={s with pc:=mainPC 448,precision:=some b}:=by
  apply main_state_ext
  all_goals simp [runFrom,transition,hpc,hs,hp,main_code_447,hvalue,not_lt_of_ge hb]

theorem main_cache_then_precision {inputOrder cap:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (n kd kp:ℕ) (hv:ControlGrowth.Valid n kd kp)
    (hpc:s.pc=mainPC 1) (hs:s.status=.running) (hp:s.precision=none)
    (hvalues:∀i:Fin 441,s.naturals (mainN ⟨i.val,by have:=i.isLt;omega⟩)=
      eval (inputData n kd kp) (table i.val)):
    let out:=runFrom mainProgram A tape s 447
    out.pc=mainPC 448 ∧ out.status=.running ∧ out.precision=some (requestedPrecision n kd kp) ∧
      out.memory=s.memory ∧ out.usedBits=s.usedBits ∧ out.reals=s.reals ∧
      (∀i:Fin 441,out.naturals (cacheTable i)=eval (inputData n kd kp) (table i.val)) ∧
      out.naturals (cacheN 0)=0 ∧
      ∀j:Fin 16,out.naturals (cacheN ⟨j.val,by have:=j.isLt;omega⟩)=
        (mainCachePrepare s).naturals (cacheN ⟨j.val,by have:=j.isLt;omega⟩):=by
  let p:=mainCachePrepare s
  have ep:=main_cache_prepare_steps A tape s hpc hs
  have controls:=main_cache_prepare_controls s
  have hpZero:p.naturals (cacheN 0)=0:=controls.1
  have ppc:p.pc=mainPC 6:=rfl
  have ps:p.status=.running:=hs
  have pp:p.precision=none:=hp
  have copied:=main_cache_entry A tape p ppc ps hpZero
  let q:=runFrom mainProgram A tape p 441
  have qTable:∀i:Fin 441,q.naturals (cacheTable i)=eval (inputData n kd kp) (table i.val):=by
    intro i
    exact (copied.2.2.2.2.2.2.1 i).trans ((main_cache_prepare_input s i).trans (hvalues i))
  have qPrecision:q.precision=none:=copied.2.2.1.trans pp
  have bvalue:q.naturals (cacheTable 359)=requestedPrecision n kd kp:=by
    rw [qTable]
    change eval (inputData n kd kp) (table 359)=requestedPrecision n kd kp
    rw [table_precisionExpr]
    exact (precision_correct n kd kp hv).1
  have eqSelect:=main_select_precision A tape q (requestedPrecision n kd kp)
    (requestedPrecision_ge_two n kd kp) copied.1 copied.2.1 qPrecision bvalue
  have he:runFrom mainProgram A tape s 447={q with pc:=mainPC 448,precision:=some (requestedPrecision n kd kp)}:=by
    rw [show 447=5+(441+1) by decide,runFrom_add,ep,runFrom_add,eqSelect]
  have qHeader:∀j:Fin 16,q.naturals (cacheN ⟨j.val,by have:=j.isLt;omega⟩)=
      p.naturals (cacheN ⟨j.val,by have:=j.isLt;omega⟩):=by
    intro j
    change (runFrom mainProgram A tape p 441).naturals _=_
    rw [cacheState_run A tape p 441 le_rfl ppc ps hpZero]
    apply cacheNaturals_before
    change familyNaturalCount mainSources+512+j.val<familyNaturalCount mainSources+528
    have:=j.isLt
    omega
  rw [he]
  exact ⟨rfl,copied.2.1,rfl,copied.2.2.2.1,copied.2.2.2.2.1,copied.2.2.2.2.2.1,
    qTable,copied.2.2.2.2.2.2.2,qHeader⟩

end SchurFormal.MainVM
