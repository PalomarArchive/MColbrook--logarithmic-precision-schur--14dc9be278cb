module
public import Schur.MainGridRunBounds
public import Schur.MainGridCache
public import Schur.MainRootRun
public section
namespace SchurFormal.MainVM
open Operational NativeControl ExplicitSchedule ControlGrowth RandomWordVM BFSPhysical CellSubdivision
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem main_grid_root_run {inputOrder cap n:ℕ}
    (A:Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape:FairBitTape cap)
    (s:MachineState mainProgram) (kd kp start:ℕ) (hv:Valid n kd kp)
    (hpc:s.pc=mainPC 621) (ctx:MainScheduleContext s n kd kp)
    (he:s.naturals (mainN 137)=n*n)
    (hspacing:realValue (s.reals (cacheR 1))=(requestParameters n kd kp).gridStep)
    (hbits:s.usedBits=start) (hcap:start+2*(requestParameters n kd kp).mG≤cap)
    (heap:∀j:Fin 17,s.naturals (heapBaseRegister j)=j.val*BFSHeap.stride n)
    (hzeroBasis:∀a,BFSHeap.base n .basis≤a → a<BFSHeap.base n .basis+2*n*n → realValue (s.memory a)=0)
    (hzeroMarkers:∀ i,0 < i → i < n → realValue (s.memory (BFSHeap.base n .markers+i))=0)
    (storage:StorageInvariant s) (hNat:∀r,s.naturals r≤mainNativeEnvelope n kd kp):
    let p:=requestParameters n kd kp
    let t:=runFrom mainProgram A tape s ((10*p.mG+38)+(5*n+40))
    let alpha:=8*(2:ℝ)^(-(p.H:ℤ))*((readWord tape start p.mG:ℝ)/(2:ℝ)^p.mG)
    let beta:=8*(2:ℝ)^(-(p.H:ℤ))*((readWord tape (start+p.mG) p.mG:ℝ)/(2:ℝ)^p.mG)
    MainScheduleContext t n kd kp ∧ t.pc=mainPC 720 ∧ t.usedBits=start+2*p.mG ∧
      QRFactorVM.factorMemoryMatrix n t.memory (BFSHeap.base n .basis)=1 ∧
      PhysicalPartition t.memory n (BFSHeap.base n .markers) (BFSHeap.base n .cells)
        [⟨n,rootCell alpha beta⟩] ∧
      StorageInvariant t ∧ t.naturals (cacheN 600)=n*n ∧
      (∀j:Fin 1024,j≠600 → t.naturals (cacheN j)=s.naturals (cacheN j)) ∧
      realValue (t.reals (cacheR 6))=alpha ∧ realValue (t.reals (cacheR 7))=beta ∧
      (∀j:Fin 128,j≠6 → j≠7 → t.reals (cacheR j)=s.reals (cacheR j)) ∧
      (∀a,(a<BFSHeap.base n .basis ∨ BFSHeap.base n .basis+2*n*n≤a) →
        a≠BFSHeap.base n .markers → a≠BFSHeap.base n .markers+n →
        (a<BFSHeap.base n .cells ∨ BFSHeap.base n .cells+4≤a) → t.memory a=s.memory a) ∧
      (∀r,t.naturals r≤mainNativeEnvelope n kd kp) ∧
      ∀u,u≤(10*p.mG+38)+(5*n+40) → ∀r,
        (runFrom mainProgram A tape s u).naturals r≤mainNativeEnvelope n kd kp^(2^48):=by
  let p:=requestParameters n kd kp
  let M:=mainNativeEnvelope n kd kp
  let g:=runFrom mainProgram A tape s (10*p.mG+38)
  let out:=runFrom mainProgram A tape g (5*n+40)
  have grid:=main_grid_run_entry A tape s n kd kp start hv hpc ctx he hspacing hbits hcap storage
  have gridN:=main_grid_run_natural_bounds A tape s n kd kp start hv hpc ctx he hspacing hbits hcap storage hNat
  have gridCache:=main_grid_run_cache_naturals A tape s n kd kp start hv hpc ctx he hspacing hbits hcap storage
  have gStorage:StorageInvariant g:=runFrom_storageInvariant mainProgram A tape s storage _
  have gHeap:∀j:Fin 17,g.naturals (heapBaseRegister j)=j.val*BFSHeap.stride n:=by
    intro j
    exact (grid.2.2.2.2.2.2.2.2 j).trans (heap j)
  have gBasis:∀a,BFSHeap.base n .basis≤a → a<BFSHeap.base n .basis+2*n*n → realValue (g.memory a)=0:=by
    intro a hlo hhi
    rw [grid.2.2.2.1]
    exact hzeroBasis a hlo hhi
  have gMarkers:∀ i,0 < i → i < n → realValue (g.memory (BFSHeap.base n .markers+i))=0:=by
    intro i hi hn
    rw [grid.2.2.2.1]
    exact hzeroMarkers i hi hn
  let jx:=wordOfBits (segmentTape tape start p.mG)
  let jy:=wordOfBits (segmentTape tape (start+p.mG) p.mG)
  have gx:realValue (g.reals (mainR 9))=8*(2:ℝ)^(-(p.H:ℤ))*((jx.val:ℝ)/(2:ℝ)^p.mG):=by
    simpa only [jx,segment_word] using grid.2.2.2.2.1
  have gy:realValue (g.reals (mainR 10))=8*(2:ℝ)^(-(p.H:ℤ))*((jy.val:ℝ)/(2:ℝ)^p.mG):=by
    simpa only [jy,segment_word] using grid.2.2.2.2.2.1
  have result:=main_root_run A tape g kd kp hv grid.2.1 grid.1 gHeap gBasis gMarkers
    jx jy gx gy gStorage gridN.1
  have rr:MainRootedReturn g out n kd kp (g.reals (mainR 9)) (g.reals (mainR 10)):=result.1
  have execution:runFrom mainProgram A tape s ((10*p.mG+38)+(5*n+40))=out:=runFrom_add A tape s _ _
  have hM:1≤M:=by have hh:=(main_envelope_basic n kd kp hv).1;omega
  have gridPrefix:∀u,u≤10*p.mG+38 → ∀r,(runFrom mainProgram A tape s u).naturals r≤M^(2^48):=by
    intro u hu r
    exact (gridN.2 u hu r).trans (Nat.pow_le_pow_right hM (by decide))
  have rootPrefix:∀u,u≤5*n+40 → ∀r,(runFrom mainProgram A tape g u).naturals r≤M^(2^48):=by
    intro u hu r
    exact (result.2.2 u hu r).trans (Nat.pow_le_pow_right hM (by decide))
  have allPrefix:=prefix_naturals_append A tape s g (10*p.mG+38) (5*n+40) (M^(2^48)) rfl
    gridPrefix rootPrefix
  have runResult:runFrom mainProgram A tape s
      ((10*(requestParameters n kd kp).mG+38)+(5*n+40))=out:=execution
  dsimp only
  simp only [runResult]
  refine ⟨rr.context,rr.pc,rr.bits.trans grid.2.2.1,rr.basis,?_,rr.storage,?_,?_,?_,?_,?_,?_,result.2.1,allPrefix⟩
  · have part:=rr.partition
    rw [gx,gy] at part
    simpa only [jx,jy,segment_word] using part
  · exact (rr.cacheN 600).trans grid.2.2.2.2.2.2.2.1
  · intro j hj
    exact (rr.cacheN j).trans (gridCache j hj)
  · exact (congrArg realValue rr.alpha).trans grid.2.2.2.2.1
  · exact (congrArg realValue rr.beta).trans grid.2.2.2.2.2.1
  · intro j hj6 hj7
    exact (rr.cacheR j hj6 hj7).trans (grid.2.2.2.2.2.2.1 j)
  · intro a hb hm hn hc
    exact (rr.memory a hb hm hn hc).trans (congrFun grid.2.2.2.1 a)

end SchurFormal.MainVM
