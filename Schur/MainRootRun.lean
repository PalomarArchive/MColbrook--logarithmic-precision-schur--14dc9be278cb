module
public import Schur.MainRootSetupProperties
public import Schur.MainRootRunCall
public import Schur.MainRootRunLayout
public import Schur.MainRootRunMemory
public import Schur.MainSimpleControl
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeControl.Compiler NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
open RootInitializationVM BFSPhysical CellSubdivision
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

structure MainRootedReturn (initial current:MachineState mainProgram) (n kd kp:ℕ) (ax ay:BinaryFloat):Prop where
  context:MainScheduleContext current n kd kp
  pc:current.pc=mainPC 720
  bits:current.usedBits=initial.usedBits
  basis:QRFactorVM.factorMemoryMatrix n current.memory (BFSHeap.base n .basis)=1
  partition:PhysicalPartition current.memory n (BFSHeap.base n .markers) (BFSHeap.base n .cells)
    [⟨n,rootCell (realValue ax) (realValue ay)⟩]
  storage:StorageInvariant current
  cacheN:∀j,current.naturals (cacheN j)=initial.naturals (cacheN j)
  alpha:current.reals (cacheR 6)=ax
  beta:current.reals (cacheR 7)=ay
  cacheR:∀j,j≠6 → j≠7 → current.reals (cacheR j)=initial.reals (cacheR j)
  memory:∀a,(a < BFSHeap.base n .basis ∨ BFSHeap.base n .basis+2*n*n≤a) →
    a≠BFSHeap.base n .markers → a≠BFSHeap.base n .markers+n →
    (a < BFSHeap.base n .cells ∨ BFSHeap.base n .cells+4≤a) → current.memory a=initial.memory a

theorem main_root_run {inputOrder cap n:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:Fin cap→Bool)
    (s:MachineState mainProgram) (kd kp:ℕ) (hv:Valid n kd kp)
    (hpc:s.pc=mainPC 680) (ctx:MainScheduleContext s n kd kp)
    (heap:∀j:Fin 17,s.naturals (heapBaseRegister j)=j.val*BFSHeap.stride n)
    (hzeroBasis:∀a,BFSHeap.base n .basis≤a → a < BFSHeap.base n .basis+2*n*n → realValue (s.memory a)=0)
    (hzeroMarkers:∀i,0 < i → i < n → realValue (s.memory (BFSHeap.base n .markers+i))=0)
    (jx jy:Fin (2^(requestParameters n kd kp).mG))
    (hx:realValue (s.reals (mainR 9))=8*(2:ℝ)^(-((requestParameters n kd kp).H:ℤ))*
      ((jx.val:ℝ)/(2:ℝ)^(requestParameters n kd kp).mG))
    (hy:realValue (s.reals (mainR 10))=8*(2:ℝ)^(-((requestParameters n kd kp).H:ℤ))*
      ((jy.val:ℝ)/(2:ℝ)^(requestParameters n kd kp).mG))
    (storage:StorageInvariant s) (hNat:∀r,s.naturals r≤mainNativeEnvelope n kd kp):
    let out:=runFrom mainProgram A tape s (5*n+40)
    MainRootedReturn s out n kd kp (s.reals (mainR 9)) (s.reals (mainR 10)) ∧
      (∀r,out.naturals r≤mainNativeEnvelope n kd kp) ∧
      (∀t,t≤5*n+40 → ∀r,(runFrom mainProgram A tape s t).naturals r≤mainNativeEnvelope n kd kp^(2^17)):=by
  let b:=requestedPrecision n kd kp
  let M:=mainNativeEnvelope n kd kp
  let ax:=s.reals (mainR 9)
  let ay:=s.reals (mainR 10)
  let u:=rootSetup s b
  have eu:runFrom mainProgram A tape s 11=u:=rootSetup_steps A tape s b hpc ctx.status ctx.precision
  obtain ⟨cu,upc,un,ub,um,uc,ux,uy⟩:=main_root_setup_inputs s n kd kp hv ctx heap
  have setupMeta:=root_setup_metadata s b
  have setupN:=root_setup_cache_naturals s b
  have setupR:=root_setup_cache_reals s b
  have hn:s.naturals (cacheTable 0)=n:=(ctx.values 0).trans (scheduleValue_order n kd kp hv)
  have uMemory:u.memory=Function.update s.memory (BFSHeap.base n .markers+n) (roundBits b 1):=by
    rw [root_setup_memory,heap 13,hn]
    rfl
  have layout:=main_root_memory_layout n hv.1
  have room:=main_root_native_layout n kd kp hv
  have gridDomain:=main_root_grid_domain n kd kp hv
  have hM:2≤M:=by have hh:=(main_envelope_basic n kd kp hv).1;omega
  have literal:NativeLiteralBound mainProgram M:=fixed_native_literal_bound mainProgram M (main_envelope_basic n kd kp hv).2.2.1
  have sentinel:s.naturals (heapBaseRegister 13)+s.naturals (cacheTable 0)≤M:=by
    rw [heap 13,hn]
    exact room.1
  have uNat:=root_setup_natural_reset s b M ctx.zero hNat sentinel
  have uPrefix:∀t,t≤11 → ∀r,(runFrom mainProgram A tape s t).naturals r≤M^(2^17):=by
    intro t ht r
    exact runFrom_prefix_naturals_bound A tape s M 17 hM literal hNat t (by omega) r
  let q:=runFrom mainProgram A tape u (5*n+28)
  obtain ⟨cq,qpc,qbits,qmemory,qnc,qrc,qNat,qPrefix⟩:=main_root_initialization_bounded_call A tape u n kd kp
    (BFSHeap.base n .basis) (BFSHeap.base n .markers) (BFSHeap.base n .cells) ax ay
    upc cu un ub um uc ux uy M hM uNat room.2.1 room.2.2.1 room.2.2.2
  let out:MachineState mainProgram:={q with pc:=mainPC 720}
  have tail:runFrom mainProgram A tape q 1=out:=by
    apply main_jump_one A tape q (mainPC 720) cq.status
    rw [qpc]
    exact main_return_code_8
  have execution:runFrom mainProgram A tape s (5*n+40)=out:=by
    rw [show 5*n+40=11+((5*n+28)+1) by omega,runFrom_add,eu,runFrom_add,tail]
  have fullMemory:out.memory=rootInitializedMemory
      (Function.update s.memory (BFSHeap.base n .markers+n) (roundBits b 1)) b n
      (BFSHeap.base n .basis) (BFSHeap.base n .markers) (BFSHeap.base n .cells) ax ay:=by
    change q.memory=_
    rw [qmemory,uMemory]
  have basis:QRFactorVM.factorMemoryMatrix n out.memory (BFSHeap.base n .basis)=1:=by
    rw [fullMemory]
    exact root_with_sentinel_identity s.memory b n _ _ _ ax ay (requestedPrecision_ge_two n kd kp)
      layout.1 layout.2 hzeroBasis
  have partition:PhysicalPartition out.memory n (BFSHeap.base n .markers) (BFSHeap.base n .cells)
      [⟨n,rootCell (realValue ax) (realValue ay)⟩]:=by
    rw [fullMemory]
    exact root_with_sentinel_partition s.memory b n _ _ _ (requestParameters n kd kp).H
      (requestParameters n kd kp).mG ax ay jx jy hv.1 (requestedPrecision_ge_two n kd kp)
      gridDomain.1 gridDomain.2 layout.1 layout.2 hzeroMarkers hx hy
  have stored:StorageInvariant out:=by
    have st:=runFrom_storageInvariant mainProgram A tape s storage (5*n+40)
    rwa [execution] at st
  have finalPrefix:∀t,t≤1 → ∀r,(runFrom mainProgram A tape q t).naturals r≤M^(2^17):=by
    intro t ht r
    exact runFrom_prefix_naturals_bound A tape q M 17 hM literal qNat t (by omega) r
  have rest:=prefix_naturals_append A tape u q (5*n+28) 1 (M^(2^17)) rfl qPrefix finalPrefix
  have allPrefix:=prefix_naturals_append A tape s u 11 ((5*n+28)+1) (M^(2^17)) eu uPrefix rest
  dsimp only
  rw [execution]
  refine ⟨⟨main_schedule_context_pc q (mainPC 720) n kd kp cq,rfl,qbits.trans setupMeta.1,basis,partition,
    stored,?_,?_,?_,?_,?_⟩,qNat,?_⟩
  · intro j;exact (qnc j).trans (setupN j)
  · exact (qrc 6).trans setupR.1
  · exact (qrc 7).trans setupR.2.1
  · intro j hj6 hj7;exact (qrc j).trans (setupR.2.2 j hj6 hj7)
  · intro a hb hm hs hc
    rw [fullMemory]
    exact root_with_sentinel_outside s.memory b n _ _ _ a ax ay hb hm hs hc
  · simpa only [show 11+((5*n+28)+1)=5*n+40 by omega] using allPrefix

end SchurFormal.MainVM
