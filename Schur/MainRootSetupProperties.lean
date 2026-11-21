module
public import Schur.MainRootSetup
public import Schur.MainRootCall
public import Schur.MainSamplerResources
public import Schur.MainRegisterFacts
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeControl.Compiler NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000
set_option linter.unusedSimpArgs false

theorem root_setup_metadata (s:MachineState mainProgram) (b:ℕ):
    (rootSetup s b).usedBits=s.usedBits ∧ (rootSetup s b).precision=s.precision ∧
    (rootSetup s b).status=s.status:=⟨rfl,rfl,rfl⟩

theorem root_setup_cache_naturals (s:MachineState mainProgram) (b:ℕ):
    ∀j,(rootSetup s b).naturals (cacheN j)=s.naturals (cacheN j):=by
  intro j
  simp [rootSetup,rootSetupOp680,rootSetupOp681,rootSetupOp682,rootSetupOp683,rootSetupOp684,rootSetupOp685,rootSetupOp686,rootSetupOp687,rootSetupOp688,rootSetupOp689,rootSetupOp690,Function.update_apply,cacheN_ne_mainN]

theorem root_setup_cache_reals (s:MachineState mainProgram) (b:ℕ):
    (rootSetup s b).reals (cacheR 6)=s.reals (mainR 9) ∧
    (rootSetup s b).reals (cacheR 7)=s.reals (mainR 10) ∧
    (∀j,j≠6 → j≠7 → (rootSetup s b).reals (cacheR j)=s.reals (cacheR j)):=by
  have eqcache (i j:Fin 128):cacheR i=cacheR j ↔ i=j:=cacheR_injective.eq_iff
  have eqmain (i j:Fin 256):mainR i=mainR j ↔ i=j:=mainR_injective.eq_iff
  have n60 : cacheR 6≠mainR 0:=cacheR_ne_mainR 6 0
  have n65 : cacheR 6≠mainR 5:=cacheR_ne_mainR 6 5
  have n70 : cacheR 7≠mainR 0:=cacheR_ne_mainR 7 0
  have n74 : cacheR 7≠mainR 4:=cacheR_ne_mainR 7 4
  have n106 : mainR 10≠cacheR 6:=mainR_ne_cacheR 10 6
  refine ⟨?_,?_,?_⟩
  · simp [rootSetup,rootSetupOp680,rootSetupOp681,rootSetupOp682,rootSetupOp683,rootSetupOp684,rootSetupOp685,rootSetupOp686,rootSetupOp687,rootSetupOp688,rootSetupOp689,rootSetupOp690,Function.update_apply,eqcache,eqmain,cacheR_ne_mainR,mainR_ne_cacheR,n60,n65,n70,n74,n106]
  · simp [rootSetup,rootSetupOp680,rootSetupOp681,rootSetupOp682,rootSetupOp683,rootSetupOp684,rootSetupOp685,rootSetupOp686,rootSetupOp687,rootSetupOp688,rootSetupOp689,rootSetupOp690,Function.update_apply,eqcache,eqmain,cacheR_ne_mainR,mainR_ne_cacheR,n60,n65,n70,n74,n106]
  · intro j hj6 hj7
    have nj0 : cacheR j≠mainR 0:=cacheR_ne_mainR j 0
    have nj5 : cacheR j≠mainR 5:=cacheR_ne_mainR j 5
    have nj4 : cacheR j≠mainR 4:=cacheR_ne_mainR j 4
    simp [rootSetup,rootSetupOp680,rootSetupOp681,rootSetupOp682,rootSetupOp683,rootSetupOp684,rootSetupOp685,rootSetupOp686,rootSetupOp687,rootSetupOp688,rootSetupOp689,rootSetupOp690,Function.update_apply,eqcache,eqmain,cacheR_ne_mainR,mainR_ne_cacheR,hj6,hj7,nj0,nj5,nj4,n74,n106]

theorem root_setup_memory (s:MachineState mainProgram) (b:ℕ):
    (rootSetup s b).memory=Function.update s.memory
      (s.naturals (heapBaseRegister 13)+s.naturals (cacheTable 0)) (roundBits b 1):=by
  simp [rootSetup,rootSetupOp680,rootSetupOp681,rootSetupOp682,rootSetupOp683,rootSetupOp684,rootSetupOp685,rootSetupOp686,rootSetupOp687,rootSetupOp688,rootSetupOp689,rootSetupOp690,naturalOperation,heapBaseRegister,cacheTable,cacheN_ne_mainN,Function.update_apply,
    mainR_injective.eq_iff,mainR_ne_cacheR,cacheR_ne_mainR,cacheR_injective.eq_iff]

theorem main_root_setup_inputs (s:MachineState mainProgram) (n kd kp:ℕ)
    (hv:Valid n kd kp) (ctx:MainScheduleContext s n kd kp)
    (heap:∀j:Fin 17,s.naturals (heapBaseRegister j)=j.val*BFSHeap.stride n):
    let u:=rootSetup s (requestedPrecision n kd kp)
    MainScheduleContext u n kd kp ∧ u.pc=mainEmbedding_8.labels 0 ∧
    u.naturals (mainN 32)=n ∧ u.naturals (mainN 33)=BFSHeap.base n .basis ∧
    u.naturals (mainN 34)=BFSHeap.base n .markers ∧ u.naturals (mainN 35)=BFSHeap.base n .cells ∧
    u.reals (mainR 4)=s.reals (mainR 9) ∧ u.reals (mainR 5)=s.reals (mainR 10):=by
  have hn:s.naturals (cacheTable 0)=n:=(ctx.values 0).trans (scheduleValue_order n kd kp hv)
  have hnCache:s.naturals (cacheN 16)=n:=hn
  have hBasis:s.naturals (cacheN 515)=3*BFSHeap.stride n:=heap 3
  have hMarkers:s.naturals (cacheN 525)=13*BFSHeap.stride n:=heap 13
  have hCells:s.naturals (cacheN 524)=12*BFSHeap.stride n:=heap 12
  have eqNat (i j:Fin 512):mainN i=mainN j ↔ i=j:=mainN_injective.eq_iff
  have eqcache (i j:Fin 128):cacheR i=cacheR j ↔ i=j:=cacheR_injective.eq_iff
  have eqmain (i j:Fin 256):mainR i=mainR j ↔ i=j:=mainR_injective.eq_iff
  have n74 : cacheR 7≠mainR 4:=cacheR_ne_mainR 7 4
  have n106 : mainR 10≠cacheR 6:=mainR_ne_cacheR 10 6
  refine ⟨main_context_transport s _ n kd kp ctx ctx.status rfl (root_setup_cache_naturals s _),?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp [rootSetup,rootSetupOp680,rootSetupOp681,rootSetupOp682,rootSetupOp683,rootSetupOp684,rootSetupOp685,rootSetupOp686,rootSetupOp687,rootSetupOp688,rootSetupOp689,rootSetupOp690,naturalOperation,heapBaseRegister,cacheTable,cacheN_ne_mainN,Function.update_apply,
    eqcache,eqmain,eqNat,cacheR_ne_mainR,mainR_ne_cacheR,ctx.zero,hn,heap,BFSHeap.base,BFSHeap.slot,
    hnCache,hBasis,hMarkers,hCells,n74,n106]
  all_goals rfl

theorem root_setup_natural_reset (s:MachineState mainProgram) (b M:ℕ)
    (zero:s.naturals (cacheN 0)=0) (hNat:∀j,s.naturals j≤M)
    (hend:s.naturals (heapBaseRegister 13)+s.naturals (cacheTable 0)≤M):
    ∀j,(rootSetup s b).naturals j≤M:=by
  intro j
  simp [rootSetup,rootSetupOp680,rootSetupOp681,rootSetupOp682,rootSetupOp683,rootSetupOp684,rootSetupOp685,rootSetupOp686,rootSetupOp687,rootSetupOp688,rootSetupOp689,rootSetupOp690,naturalOperation,heapBaseRegister,cacheTable,cacheN_ne_mainN,Function.update_apply,zero]
  split_ifs <;> first | exact hNat _ | exact hend

end SchurFormal.MainVM
