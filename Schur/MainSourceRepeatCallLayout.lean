module
public import Schur.MainSourceRepeatCall
public section
namespace SchurFormal.MainVM
open Operational BFSLevelVM BFSRepeatVM SubdivisionValue ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem main_repeat_buffers_before_output (n : ℕ) (R : ℝ) (j : ℕ) :
    (mainRepeatData n R j).schur+2*n*n≤BFSHeap.base n .output ∧
      (mainRepeatData n R j).basis+2*n*n≤BFSHeap.base n .output := by
  dsimp only [mainRepeatData,mainSweepData]
  cases h:levelHorizontal j
  · exact ⟨BFSHeap.output_fresh n .schur (by decide),BFSHeap.output_fresh n .basis (by decide)⟩
  · exact ⟨BFSHeap.output_fresh n .raw (by decide),BFSHeap.output_fresh n .newBasis (by decide)⟩

/-- The same concrete successful Main call, retaining its static output-copy
separations. The operational proof follows main_subdivision_some. -/
theorem main_subdivision_some_layout {n cap : ℕ} (tape : FairBitTape cap)
    (A Ghat : Matrix (Fin n) (Fin n) ℂ) (s : MachineState mainProgram)
    (kd kp : ℕ) (hv : Valid n kd kp) (ready : MainReadyToSubdivide tape A Ghat s kd kp)
    (room : 2*(requestParameters n kd kp).mU*n^3+2*(requestParameters n kd kp).mG≤cap)
    (final : State n)
    (success : runSubdivision tape (requestedSubdivisionControls n kd kp (requestedPrecision n kd kp))
      (requestParameters n kd kp).D
      (formationInput (requestedPrecision n kd kp) (requestParameters n kd kp).gamma A Ghat)
      (mainInitialAlpha tape n kd kp) (mainInitialBeta tape n kd kp)
      (mainInitialBits n kd kp+2*(requestParameters n kd kp).mG) (n*n)=some final) :
    ∃T≤(requestParameters n kd kp).D*
        sourceRepeatLevelBudget (requestedSubdivisionControls n kd kp (requestedPrecision n kd kp)) n+39,
      let out:=runFrom mainProgram A tape s T
      MainScheduleContext out n kd kp ∧ out.pc=mainPC 850 ∧ out.naturals (mainN 23)=0 ∧
        out.usedBits=final.usedBits ∧
        QRFactorVM.factorMemoryMatrix n out.memory (out.naturals (mainN 9))=final.S ∧
        QRFactorVM.factorMemoryMatrix n out.memory (out.naturals (mainN 54))=final.Q ∧
        (∀j,out.naturals (cacheN j)=s.naturals (cacheN j)) ∧
        (∀j,out.reals (cacheR j)=s.reals (cacheR j)) ∧ StorageInvariant out ∧
        out.naturals (mainN 9)+2*n*n≤BFSHeap.base n .output ∧
        out.naturals (mainN 54)+2*n*n≤BFSHeap.base n .output := by
  let b:=requestedPrecision n kd kp
  let p:=requestedSubdivisionControls n kd kp b
  let t:=subdivisionSetup s b
  have setup:=subdivisionSetup_steps A tape s b ready.pc ready.context.status ready.context.precision
  have context:=subdivision_setup_context s b n kd kp ready.context
  have startPC:t.pc=mainEmbedding_9.labels 0:=rfl
  obtain ⟨T,hT,pc,hs,flag,last,q,inv,origin⟩:=main_requested_repeat_some tape A Ghat s kd kp hv ready room final success
  let u : MachineState actualSubdivisionProgram:=projectState mainEmbedding_9.toRegisterEmbedding 0 t
  let src : MachineState actualSubdivisionProgram:=runFrom actualSubdivisionProgram A tape u T
  have sourceOrigin : src={q with pc:=repeatLabel actualLocalSplitKernel 19 (by decide)}:=origin
  let dst:=runFrom mainProgram A tape t T
  have srcPC:src.pc=repeatLabel actualLocalSplitKernel 19 (by decide):=pc
  have srcStatus:src.status=.running:=hs
  have hf:=kernel_subroutine_call mainEmbedding_9 (repeatLabel actualLocalSplitKernel 19 (by decide)) 30
    (repeat_code_19 actualLocalSplitKernel) (fun _ h=>h) A tape t T startPC ⟨srcPC,srcStatus⟩
  have dstPC:dst.pc=mainEmbedding_9.labels (repeatLabel actualLocalSplitKernel 19 (by decide)):=hf.1
  have dstStatus:dst.status=.running:=hf.2.1
  have memory:dst.memory=src.memory:=hf.2.2.1
  have bits:dst.usedBits=src.usedBits:=hf.2.2.2.2.1
  have nc:∀j,dst.naturals (cacheN j)=t.naturals (cacheN j):=by
    intro j
    exact hf.2.2.2.2.2.2.2.2 _ (main_block_natural_cache_disjoint 9 mainEmbedding_9 (fun _=>rfl) j)
  have rc:∀j,dst.reals (cacheR j)=t.reals (cacheR j):=by
    intro j
    exact hf.2.2.2.2.2.2.2.1 _ (main_block_real_cache_disjoint 9 mainEmbedding_9 (fun _=>rfl) j)
  have natural (i : Fin 256) : dst.naturals (mainEmbedding_9.naturals i)=src.naturals i:=hf.2.2.2.2.2.2.1 i
  have natural9:dst.naturals (mainN 9)=src.naturals 9:=natural 9
  have natural54:dst.naturals (mainN 54)=src.naturals 54:=natural 54
  have precision:dst.precision=some b:=by
    have sourcePrecision:src.precision=some b:=by rw [sourceOrigin];exact inv.state.context.precision
    exact hf.2.2.2.1.trans sourcePrecision
  have srcBits:src.usedBits=final.usedBits:=by rw [sourceOrigin];exact inv.state.bits
  have srcS:QRFactorVM.factorMemoryMatrix n src.memory (src.naturals 9)=final.S:=by
    rw [sourceOrigin]
    change QRFactorVM.factorMemoryMatrix n q.memory (q.naturals 9)=final.S
    have addr:q.naturals 9=(mainRepeatData n p.magnitude last).schur:=inv.state.context.schur
    rw [addr]
    exact inv.state.schur
  have srcQ:QRFactorVM.factorMemoryMatrix n src.memory (src.naturals 54)=final.Q:=by
    rw [sourceOrigin]
    change QRFactorVM.factorMemoryMatrix n q.memory (q.naturals 54)=final.Q
    have addr:q.naturals 54=(mainRepeatData n p.magnitude last).basis:=inv.state.context.basis
    rw [addr]
    exact inv.state.basis
  have srcAddr9:src.naturals 9=(mainRepeatData n p.magnitude last).schur:=by
    rw [sourceOrigin]
    exact inv.state.context.schur
  have srcAddr54:src.naturals 54=(mainRepeatData n p.magnitude last).basis:=by
    rw [sourceOrigin]
    exact inv.state.context.basis
  have outputRoom:=main_repeat_buffers_before_output n p.magnitude last
  have dstRoom9:dst.naturals (mainN 9)+2*n*n≤BFSHeap.base n .output:=by
    rw [natural9,srcAddr9]
    exact outputRoom.1
  have dstRoom54:dst.naturals (mainN 54)+2*n*n≤BFSHeap.base n .output:=by
    rw [natural54,srcAddr54]
    exact outputRoom.2
  let out : MachineState mainProgram:={dst with pc:=mainPC 850}
  have jump:runFrom mainProgram A tape dst 1=out:=by
    apply main_jump_one A tape dst (mainPC 850) dstStatus
    rw [dstPC]
    exact main_return_code_9
  have execution:runFrom mainProgram A tape s (33+(T+1))=out:=by
    rw [runFrom_add,setup,runFrom_add,jump]
  refine ⟨33+(T+1),?_,?_⟩
  · change 33+(T+1)≤(requestParameters n kd kp).D*sourceRepeatLevelBudget p n+39
    have bound:T≤(requestParameters n kd kp).D*sourceRepeatLevelBudget p n+5:=hT
    omega
  · rw [execution]
    refine ⟨main_context_transport t out n kd kp context dstStatus (precision.trans context.precision.symm) nc,
      rfl,(natural 23).trans flag,bits.trans srcBits,?_,?_,?_,?_,?_,dstRoom9,dstRoom54⟩
    · change QRFactorVM.factorMemoryMatrix n dst.memory (dst.naturals (mainN 9))=final.S
      rw [memory,natural9]
      exact srcS
    · change QRFactorVM.factorMemoryMatrix n dst.memory (dst.naturals (mainN 54))=final.Q
      rw [memory,natural54]
      exact srcQ
    · intro j
      exact (nc j).trans (subdivision_setup_cache_naturals s b j)
    · intro j
      exact (rc j).trans (subdivision_setup_cache_reals s b j)
    · have h:=runFrom_storageInvariant mainProgram A tape s ready.storage (33+(T+1))
      rwa [execution] at h

end SchurFormal.MainVM
