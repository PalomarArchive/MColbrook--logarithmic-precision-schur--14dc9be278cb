module
public import Schur.MainFormationRunSome
public import Schur.MainFormationMemory
public import Schur.MainGridRootRun
public import Schur.QRFactorColumnFrames
public section
namespace SchurFormal.MainVM
open Operational NativeControl ExplicitSchedule ControlGrowth RandomWordVM BFSPhysical CellSubdivision
open QRFactorVM MultiplyVM SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3500000

@[expose] noncomputable def mainInitialBits (n kd kp:ℕ):ℕ:=
  2*(requestParameters n kd kp).mU*(n*n)
@[expose] noncomputable def mainInitialAlpha {cap:ℕ} (tape:FairBitTape cap) (n kd kp:ℕ):ℝ:=
  let p:=requestParameters n kd kp
  8*(2:ℝ)^(-(p.H:ℤ))*((readWord tape (mainInitialBits n kd kp) p.mG:ℝ)/(2:ℝ)^p.mG)
@[expose] noncomputable def mainInitialBeta {cap:ℕ} (tape:FairBitTape cap) (n kd kp:ℕ):ℝ:=
  let p:=requestParameters n kd kp
  8*(2:ℝ)^(-(p.H:ℤ))*((readWord tape (mainInitialBits n kd kp+p.mG) p.mG:ℝ)/(2:ℝ)^p.mG)
@[expose] noncomputable def mainInitialisationCost (n kd kp:ℕ):ℕ:=
  mainFormationPreparationCost n kd kp+
    (1024*(n+1)^2*((requestParameters n kd kp).mU+(requestParameters n kd kp).J+1)+15)+
    ((10*(requestParameters n kd kp).mG+38)+(5*n+40))

structure MainReadyToSubdivide {cap n:ℕ} (tape:FairBitTape cap)
    (A Ghat:Matrix (Fin n) (Fin n) ℂ) (s:MachineState mainProgram) (kd kp:ℕ):Prop where
  context:MainScheduleContext s n kd kp
  pc:s.pc=mainPC 720
  bits:s.usedBits=mainInitialBits n kd kp+2*(requestParameters n kd kp).mG
  heap:∀j:Fin 17,s.naturals (heapBaseRegister j)=j.val*BFSHeap.stride n
  entries:s.naturals (cacheN 600)=n*n
  cap:s.naturals (cacheN 700)=n^3
  schur:factorMemoryMatrix n s.memory (BFSHeap.base n .schur)=
    formationInput (requestedPrecision n kd kp) (requestParameters n kd kp).gamma A Ghat
  basis:factorMemoryMatrix n s.memory (BFSHeap.base n .basis)=1
  partition:PhysicalPartition s.memory n (BFSHeap.base n .markers) (BFSHeap.base n .cells)
    [⟨n,rootCell (mainInitialAlpha tape n kd kp) (mainInitialBeta tape n kd kp)⟩]
  gamma:realValue (s.reals (cacheR 0))=(requestParameters n kd kp).gamma
  grid:realValue (s.reals (cacheR 1))=(requestParameters n kd kp).gridStep
  upper:realValue (s.reals (cacheR 2))=magnitudeR (requestParameters n kd kp)^100/4
  lower:realValue (s.reals (cacheR 3))=-(magnitudeR (requestParameters n kd kp)^100/4)
  logTwo:realValue (s.reals (cacheR 4))=samplerReducedLog (requestedPrecision n kd kp) (requestParameters n kd kp).J 2
  pi:realValue (s.reals (cacheR 5))=samplerRoundedPi (requestedPrecision n kd kp) (requestParameters n kd kp).J
  alpha:realValue (s.reals (cacheR 6))=mainInitialAlpha tape n kd kp
  beta:realValue (s.reals (cacheR 7))=mainInitialBeta tape n kd kp
  storage:StorageInvariant s

theorem main_initial_run_some {cap n:ℕ} (tape:FairBitTape cap)
    (A Ghat:Matrix (Fin n) (Fin n) ℂ) (kd kp:ℕ) (hv:Valid n kd kp)
    (hvalue:samplerMatrixAt tape 0 0 (n^3) (requestedPrecision n kd kp)
      (requestParameters n kd kp).J (requestParameters n kd kp).ell
      (requestParameters n kd kp).mU n n=some (Ghat,mainInitialBits n kd kp,n*n))
    (hcap:mainInitialBits n kd kp+2*(requestParameters n kd kp).mG≤cap):
    ∃steps≤mainInitialisationCost n kd kp,
      let out:=runFrom mainProgram A tape (SchurFormal.initialState mainProgram n kd kp) steps
      MainReadyToSubdivide tape A Ghat out kd kp ∧
      (∀r,out.naturals r≤mainNativeEnvelope n kd kp) ∧
      ∀u,u≤steps → ∀r,(runFrom mainProgram A tape
        (SchurFormal.initialState mainProgram n kd kp) u).naturals r≤mainNativeEnvelope n kd kp^(2^48):=by
  let p:=requestParameters n kd kp
  let M:=mainNativeEnvelope n kd kp
  let initial:=SchurFormal.initialState mainProgram n kd kp
  obtain ⟨tp,htp,ready,pNat,pPrefix⟩:=main_formation_preparation_entry A tape n kd kp hv
  let s:=runFrom mainProgram A tape initial tp
  obtain ⟨tf,htf,formed,fpc,fvalue,fNat,fPrefix⟩:=main_formation_run_some A Ghat tape s kd kp
    (mainInitialBits n kd kp) hv ready hvalue (by omega) pNat
  let f:=runFrom mainProgram A tape s tf
  have normal:f.pc=mainPC 621 ∧ MainScheduleContext f n kd kp ∧
      f.usedBits=mainInitialBits n kd kp ∧ f.naturals (mainN 143)=0 ∧ f.naturals (mainN 137)=n*n:=by
    rcases formed.outcome with hn|he
    · exact hn
    · have hh:=fpc.symm.trans he.1
      have hvv:=congrArg Fin.val hh
      change (621:ℕ)=940 at hvv
      omega
  have zero:=main_formed_zero_root_inputs s f n kd kp ready formed
  have fHeap:∀j:Fin 17,f.naturals (heapBaseRegister j)=j.val*BFSHeap.stride n:=by
    intro j
    exact (formed.cacheN _).trans (ready.heap j)
  have fGrid:realValue (f.reals (cacheR 1))=p.gridStep:=
    (congrArg realValue (formed.cacheR 1)).trans ready.grid
  let length:=(10*p.mG+38)+(5*n+40)
  let out:=runFrom mainProgram A tape f length
  have root:=main_grid_root_run A tape f kd kp (mainInitialBits n kd kp) hv fpc normal.2.1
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
  have outS:factorMemoryMatrix n out.memory (BFSHeap.base n .schur)=
      formationInput (requestedPrecision n kd kp) p.gamma A Ghat:=by
    have beforeBasis:=BFSHeap.region_separated n .schur .basis (by decide)
    have beforeCells:=BFSHeap.region_separated n .schur .cells (by decide)
    have beforeMarkers:=BFSHeap.region_separated n .schur .markers (by decide)
    have frame:factorMemoryMatrix n out.memory (BFSHeap.base n .schur)=
        factorMemoryMatrix n f.memory (BFSHeap.base n .schur):=by
      apply factor_matrix_of_memory_eq
      intro a hlo hhi
      have hb:a<BFSHeap.base n .basis:=by exact hhi.trans_le beforeBasis
      have hc:a<BFSHeap.base n .cells:=by exact hhi.trans_le beforeCells
      have hm:a<BFSHeap.base n .markers:=by exact hhi.trans_le beforeMarkers
      exact root.2.2.2.2.2.2.2.2.2.2.2.1 a (Or.inl hb) (by omega) (by omega) (Or.inl hc)
    rw [frame]
    funext i j
    exact fvalue i j
  have readyOut:MainReadyToSubdivide tape A Ghat out kd kp:=by
    refine ⟨root.1,root.2.1,root.2.2.1,outHeap,root.2.2.2.2.2.2.1,outCap,outS,
      root.2.2.2.1,root.2.2.2.2.1,?_,?_,?_,?_,?_,?_,root.2.2.2.2.2.2.2.2.1,
      root.2.2.2.2.2.2.2.2.2.1,root.2.2.2.2.2.1⟩
    · exact (congrArg realValue (rootCache 0 (by decide) (by decide))).trans ready.gamma
    · exact (congrArg realValue (rootCache 1 (by decide) (by decide))).trans ready.grid
    · exact (congrArg realValue (rootCache 2 (by decide) (by decide))).trans ready.positive
    · exact (congrArg realValue (rootCache 3 (by decide) (by decide))).trans ready.negative
    · exact (congrArg realValue (rootCache 4 (by decide) (by decide))).trans ready.logTwo
    · exact (congrArg realValue (rootCache 5 (by decide) (by decide))).trans ready.pi
  have hM:1≤M:=by have hh:=(main_envelope_basic n kd kp hv).1;omega
  have fWide:∀u,u≤tf → ∀r,(runFrom mainProgram A tape s u).naturals r≤M^(2^48):=by
    intro u hu r
    exact (fPrefix u hu r).trans (Nat.pow_le_pow_right hM (by decide))
  have throughTail:=prefix_naturals_append A tape s f tf length (M^(2^48)) rfl fWide
    root.2.2.2.2.2.2.2.2.2.2.2.2.2
  have allThrough:=prefix_naturals_append A tape initial s tp (tf+length) (M^(2^48)) rfl pPrefix throughTail
  have execution:runFrom mainProgram A tape initial (tp+(tf+length))=out:=by
    rw [Operational.runFrom_add,Operational.runFrom_add]
  refine ⟨tp+(tf+length),?_,?_⟩
  · dsimp only [mainInitialisationCost,length,p]
    omega
  · dsimp only
    rw [execution]
    exact ⟨readyOut,root.2.2.2.2.2.2.2.2.2.2.2.2.1,allThrough⟩

end SchurFormal.MainVM
