module
public import Schur.MainInitialRun
public import Schur.MainExceptionalMemory
public section
namespace SchurFormal.MainVM
open Operational NativeControl ExplicitSchedule ControlGrowth RandomWordVM BFSPhysical CellSubdivision QRFactorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3500000

structure MainRootConfiguration {cap n:ℕ} (tape:FairBitTape cap)
    (s:MachineState mainProgram) (kd kp:ℕ):Prop where
  context:MainScheduleContext s n kd kp
  pc:s.pc=mainPC 720
  bits:s.usedBits=mainInitialBits n kd kp+2*(requestParameters n kd kp).mG
  heap:∀j:Fin 17,s.naturals (heapBaseRegister j)=j.val*BFSHeap.stride n
  entries:s.naturals (cacheN 600)=n*n
  cap:s.naturals (cacheN 700)=n^3
  basis:factorMemoryMatrix n s.memory (BFSHeap.base n .basis)=1
  partition:PhysicalPartition s.memory n (BFSHeap.base n .markers) (BFSHeap.base n .cells)
    [⟨n,rootCell (mainInitialAlpha tape n kd kp) (mainInitialBeta tape n kd kp)⟩]
  upper:realValue (s.reals (cacheR 2))=magnitudeR (requestParameters n kd kp)^100/4
  lower:realValue (s.reals (cacheR 3))=-(magnitudeR (requestParameters n kd kp)^100/4)
  logTwo:realValue (s.reals (cacheR 4))=samplerReducedLog (requestedPrecision n kd kp) (requestParameters n kd kp).J 2
  pi:realValue (s.reals (cacheR 5))=samplerRoundedPi (requestedPrecision n kd kp) (requestParameters n kd kp).J
  storage:StorageInvariant s

theorem main_initial_all_paths {cap n:ℕ} (tape:FairBitTape cap)
    (A:Matrix (Fin n) (Fin n) ℂ) (kd kp:ℕ) (hv:Valid n kd kp)
    (hcap:mainInitialBits n kd kp+2*(requestParameters n kd kp).mG≤cap):
    ∃steps≤mainInitialisationCost n kd kp,
      let out:=runFrom mainProgram A tape (SchurFormal.initialState mainProgram n kd kp) steps
      out.precision=some (requestedPrecision n kd kp) ∧
      I0Memory n (requestedPrecision n kd kp) out.memory ∧
      ((out.status=.halted 0 ∧ representedOutput (n:=n) out=(1,0)) ∨
        MainRootConfiguration (n:=n) tape out kd kp) ∧
      (∀r,out.naturals r≤mainNativeEnvelope n kd kp) ∧
      ∀u,u≤steps → ∀r,(runFrom mainProgram A tape
        (SchurFormal.initialState mainProgram n kd kp) u).naturals r≤mainNativeEnvelope n kd kp^(2^48):=by
  let p:=requestParameters n kd kp
  let b:=requestedPrecision n kd kp
  let M:=mainNativeEnvelope n kd kp
  let initial:=SchurFormal.initialState mainProgram n kd kp
  obtain ⟨tp,htp,ready,pNat,pPrefix⟩:=main_formation_preparation_entry A tape n kd kp hv
  let s:=runFrom mainProgram A tape initial tp
  obtain ⟨tf,htf,formed,fNat,fPrefix⟩:=main_formation_run_all_paths A tape s kd kp hv ready
    (by change mainInitialBits n kd kp≤cap;omega) pNat
  let f:=runFrom mainProgram A tape s tf
  have fI0:=main_formed_i0_memory s f n kd kp ready formed
  have hM:1≤M:=by have hh:=(main_envelope_basic n kd kp hv).1;omega
  have fWide:∀u,u≤tf → ∀r,(runFrom mainProgram A tape s u).naturals r≤M^(2^48):=by
    intro u hu r
    exact (fPrefix u hu r).trans (Nat.pow_le_pow_right hM (by decide))
  rcases formed.outcome with normal|exceptional
  · have zero:=main_formed_zero_root_inputs s f n kd kp ready formed
    have fHeap:∀j:Fin 17,f.naturals (heapBaseRegister j)=j.val*BFSHeap.stride n:=by
      intro j
      exact (formed.cacheN _).trans (ready.heap j)
    have fGrid:realValue (f.reals (cacheR 1))=p.gridStep:=
      (congrArg realValue (formed.cacheR 1)).trans ready.grid
    let length:=(10*p.mG+38)+(5*n+40)
    let out:=runFrom mainProgram A tape f length
    have root:=main_grid_root_run A tape f kd kp (mainInitialBits n kd kp) hv normal.1 normal.2.1
      normal.2.2.2.2 fGrid normal.2.2.1 hcap fHeap zero.1 zero.2 formed.storage fNat
    have rootCache:∀j:Fin 128,j≠6 → j≠7 → out.reals (cacheR j)=s.reals (cacheR j):=by
      intro j hj6 hj7
      exact (root.2.2.2.2.2.2.2.2.2.2.1 j hj6 hj7).trans (formed.cacheR j)
    have outHeap:∀j:Fin 17,out.naturals (heapBaseRegister j)=j.val*BFSHeap.stride n:=by
      intro j
      have hj:((⟨512+j.val,by have:=j.isLt;omega⟩:Fin 1024))≠600:=by
        intro heq
        have heqv:=congrArg Fin.val heq
        change 512+j.val=600 at heqv
        have:=j.isLt
        omega
      exact (root.2.2.2.2.2.2.2.1 _ hj).trans (fHeap j)
    have outCap:out.naturals (cacheN 700)=n^3:=
      (root.2.2.2.2.2.2.2.1 700 (by decide)).trans ((formed.cacheN 700).trans ready.cap)
    have config:MainRootConfiguration (n:=n) tape out kd kp:=by
      refine ⟨root.1,root.2.1,root.2.2.1,outHeap,root.2.2.2.2.2.2.1,outCap,
        root.2.2.2.1,root.2.2.2.2.1,?_,?_,?_,?_,root.2.2.2.2.2.1⟩
      · exact (congrArg realValue (rootCache 2 (by decide) (by decide))).trans ready.positive
      · exact (congrArg realValue (rootCache 3 (by decide) (by decide))).trans ready.negative
      · exact (congrArg realValue (rootCache 4 (by decide) (by decide))).trans ready.logTwo
      · exact (congrArg realValue (rootCache 5 (by decide) (by decide))).trans ready.pi
    have outI0:I0Memory n b out.memory:=i0_memory_of_root_frame n b f.memory out.memory fI0
      root.2.2.2.2.2.2.2.2.2.2.2.1
    have throughTail:=prefix_naturals_append A tape s f tf length (M^(2^48)) rfl fWide
      root.2.2.2.2.2.2.2.2.2.2.2.2.2
    have allThrough:=prefix_naturals_append A tape initial s tp (tf+length) (M^(2^48)) rfl pPrefix throughTail
    have execution:runFrom mainProgram A tape initial (tp+(tf+length))=out:=by
      rw [runFrom_add,runFrom_add]
    refine ⟨tp+(tf+length),?_,?_⟩
    · dsimp only [mainInitialisationCost,length,p]
      omega
    · dsimp only
      rw [execution]
      exact ⟨config.context.precision,outI0,Or.inr config,root.2.2.2.2.2.2.2.2.2.2.2.2.1,allThrough⟩
  · have allThrough:=prefix_naturals_append A tape initial s tp tf (M^(2^48)) rfl pPrefix fWide
    have execution:runFrom mainProgram A tape initial (tp+tf)=f:=runFrom_add A tape initial tp tf
    refine ⟨tp+tf,?_,?_⟩
    · dsimp only [mainInitialisationCost]
      omega
    · dsimp only
      rw [execution]
      exact ⟨formed.precision,fI0,Or.inl ⟨exceptional.2,
        represented_pair_of_i0 f b (requestedPrecision_ge_two n kd kp) exceptional.2 fI0⟩,fNat,allThrough⟩

end SchurFormal.MainVM
