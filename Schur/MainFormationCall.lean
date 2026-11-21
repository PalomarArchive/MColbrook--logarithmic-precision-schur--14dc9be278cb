module
public import Schur.MainFormationSetupProperties
public import Schur.InitialFormationKernel
public import Schur.RequestedVMFormation
public section
namespace SchurFormal.MainVM
open Operational MultiplyVM NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3500000

theorem main_formation_call_some {n cap:ℕ}
    (A Ghat:Matrix (Fin n) (Fin n) ℂ) (tape:FairBitTape cap)
    (s:MachineState mainProgram) (kd kp nextBit:ℕ) (hv:Valid n kd kp)
    (h:MainFormationInputs s n kd kp) (storage:StorageInvariant s)
    (hvalue:samplerMatrixAt tape s.usedBits 0 (n^3) (requestedPrecision n kd kp)
      (requestParameters n kd kp).J (requestParameters n kd kp).ell
      (requestParameters n kd kp).mU n n=some (Ghat,nextBit,n*n))
    (hcap:nextBit≤cap):
    ∃steps≤1024*(n+1)^2*((requestParameters n kd kp).mU+(requestParameters n kd kp).J+1),
      let out:=runFrom mainProgram A tape s steps
      MainScheduleContext out n kd kp ∧ out.pc=mainEmbedding_6.labels 900 ∧
        out.usedBits=nextBit ∧ out.naturals (mainN 143)=0 ∧ out.naturals (mainN 137)=n*n ∧
        (∀i j:Fin n,memoryComplex out.memory (BFSHeap.base n .schur) n i.val j.val=
          formationInput (requestedPrecision n kd kp) (requestParameters n kd kp).gamma A Ghat i j) ∧
        StorageInvariant out ∧
        (∀j,out.naturals (cacheN j)=s.naturals (cacheN j)) ∧
        ∀j,out.reals (cacheR j)=s.reals (cacheR j):=by
  let b:=requestedPrecision n kd kp
  let p:=requestParameters n kd kp
  let src:=projectState mainEmbedding_6.toRegisterEmbedding 0 s
  have numerical:=requested_vm_hypotheses n kd kp n b hv hv.1 le_rfl le_rfl
  have order:=requested_formation_order n kd kp b hv le_rfl
  have ell1:1≤p.ell:=by
    change 1≤(requestParameters n kd kp).ell
    have hh:=numerical.endpoint
    omega
  have series1:1≤p.J:=by
    change 1≤(requestParameters n kd kp).J
    have hh:=numerical.series
    omega
  have hTwo:2*n*n≤BFSHeap.stride n:=BFSHeap.length_le_stride n .input
  have physical1:BFSHeap.base n .input+2*n*n≤BFSHeap.base n .raw:=
    BFSHeap.region_separated n .input .raw (by decide)
  have physical2:BFSHeap.base n .raw+2*n*n≤BFSHeap.base n .compact:=
    BFSHeap.region_separated n .raw .compact (by decide)
  have physical3:BFSHeap.base n .schur≤BFSHeap.base n .raw:=by
    have hh:=BFSHeap.region_separated n .schur .raw (by decide)
    omega
  have physical4:BFSHeap.base n .input+2*n*n≤BFSHeap.base n .schur:=
    BFSHeap.region_separated n .input .schur (by decide)
  have srcStorage:StorageInvariant src:=by
    have hp:src.precision=some b:=h.context.precision
    have parent:2≤b ∧ (∀i,fitsPrecision b (s.reals i)) ∧ ∀a,fitsPrecision b (s.memory a):=by
      simpa only [StorageInvariant,h.context.precision] using storage
    simp only [StorageInvariant,hp]
    exact ⟨parent.1,fun i=>parent.2.1 (mainEmbedding_6.reals i),parent.2.2⟩
  obtain ⟨steps,hsteps,value,_⟩:=InitialFormationVM.formation_entry_some A Ghat tape src b
    (BFSHeap.base n .input) (BFSHeap.base n .compact) (BFSHeap.base n .raw)
    (BFSHeap.base n .schur) p.mU p.J p.ell nextBit p.gamma
    rfl h.context.status h.context.precision h.order h.input h.sample h.scaled h.output h.width
    h.terms h.endpoint h.cap h.gamma h.logTwo h.pi hvalue ell1
    numerical.uniform numerical.precision numerical.word series1
    hcap numerical.scaled hv.1 order physical1 physical2 physical3 (Or.inr physical4) srcStorage
  have hf:=kernel_subroutine_call mainEmbedding_6 900 0 InitialFormationVM.formation_code_900
    (fun _ h=>h) A tape s steps h.pc ⟨value.pc,value.context.status⟩
  have cacheNat:∀j,(runFrom mainProgram A tape s steps).naturals (cacheN j)=s.naturals (cacheN j):=by
    intro j
    exact hf.2.2.2.2.2.2.2.2 _ (main_block_natural_cache_disjoint 6 mainEmbedding_6 (fun _=>rfl) j)
  have context:=main_context_transport s _ n kd kp h.context hf.2.1
    (hf.2.2.2.1.trans (value.context.precision.trans h.context.precision.symm)) cacheNat
  refine ⟨steps,hsteps,context,hf.1,hf.2.2.2.2.1.trans value.bits,?_,?_,?_,
    runFrom_storageInvariant _ A tape s storage steps,cacheNat,?_⟩
  · exact (hf.2.2.2.2.2.2.1 ⟨143,by change 143<192;decide⟩).trans value.context.flag
  · exact (hf.2.2.2.2.2.2.1 ⟨137,by change 137<192;decide⟩).trans value.context.used
  · intro i j
    rw [hf.2.2.1]
    exact value.value i j
  · intro j
    exact hf.2.2.2.2.2.2.2.1 _ (main_block_real_cache_disjoint 6 mainEmbedding_6 (fun _=>rfl) j)

end SchurFormal.MainVM
