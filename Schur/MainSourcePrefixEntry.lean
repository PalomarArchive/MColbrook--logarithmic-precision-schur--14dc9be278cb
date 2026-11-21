module
public import Schur.MainSourceRepeatRequestedPrefix
public import Schur.MainSubdivisionEntry
public import Schur.MainGatedLevelPackets
public section
namespace SchurFormal.MainProof
open MainVM Operational SubdivisionValue BFSPhysical BFSLevelVM BFSRepeatVM ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 65536

theorem main_source_prefix_entry {n cap : ℕ} (tape : FairBitTape cap)
    (A Ghat : Matrix (Fin n) (Fin n) ℂ) (s : MachineState mainProgram)
    (kd kp : ℕ) (hv : Valid n kd kp) (ready : MainReadyToSubdivide tape A Ghat s kd kp)
    (room : 2*(requestParameters n kd kp).mU*n^3+2*(requestParameters n kd kp).mG ≤ cap)
    (j : ℕ) (value : State n)
    (path : LevelPrefix tape (requestedSubdivisionControls n kd kp (requestedPrecision n kd kp))
      (mainSourceInitialState tape
        (formationInput (requestedPrecision n kd kp) (requestParameters n kd kp).gamma A Ghat) kd kp) j value)
    (before : j<(requestParameters n kd kp).D) (nonscalar : allScalar value.nodes=false) :
    let p := requestedSubdivisionControls n kd kp (requestedPrecision n kd kp)
    ∃T,T ≤ j*sourceRepeatLevelBudget p n+41 ∧
      let out := runFrom mainProgram A tape s T
      out.pc=mainEmbedding_9.labels 20 ∧ out.status=.running ∧
      SourceLevelState (projectState (repeatEmbedding actualLocalSplitKernel).toRegisterEmbedding 0
        (projectState mainEmbedding_9.toRegisterEmbedding 20 out))
        p (mainRepeatData n p.magnitude j) (levelHorizontal j) value ∧ StorageInvariant out := by
  let b := requestedPrecision n kd kp
  let p := requestedSubdivisionControls n kd kp b
  let e := mainEmbedding_9
  let q := subdivisionSetup s b
  let u := projectState e.toRegisterEmbedding 0 q
  obtain ⟨T,hT,spc,status,rep,_,_,_⟩ :=
    main_requested_repeat_prefix tape A Ghat s kd kp hv ready room j value path before nonscalar
  let src := runFrom actualSubdivisionProgram A tape u T
  let dst := runFrom mainProgram A tape q T
  have sourcePC : src.pc=20 := spc
  have qPC : q.pc=e.labels 0 := rfl
  have avoid := runFrom_prefix_avoids_halt A tape u T status
    (repeatLabel actualLocalSplitKernel 19 (by decide)) 30 (repeat_code_19 actualLocalSplitKernel)
  have relation := projectState_relation e.toRegisterEmbedding 0 q qPC
  have lift := runFrom_subroutine e A tape u q relation T (fun i hi _=>avoid i hi)
  have projected : projectState e.toRegisterEmbedding 20 dst=src := by
    apply MultiplyVM.state_ext
    · exact sourcePC.symm
    · funext r;exact lift.2.1 r
    · funext r;exact lift.2.2.1 r
    · exact lift.2.2.2.1
    · exact lift.2.2.2.2.1
    · exact lift.2.2.2.2.2.1
    · exact lift.2.2.2.2.2.2
  have dstPC : dst.pc=e.labels 20 := lift.1.trans (congrArg e.labels sourcePC)
  have dstStatus : dst.status=.running := lift.2.2.2.2.2.2.trans status
  have result : SourceLevelState (projectState (repeatEmbedding actualLocalSplitKernel).toRegisterEmbedding 0
      (projectState e.toRegisterEmbedding 20 dst)) p (mainRepeatData n p.magnitude j)
      (levelHorizontal j) value := by
    rw [projected]
    exact rep
  have setup := subdivisionSetup_steps A tape s b ready.pc ready.context.status ready.context.precision
  have execution : runFrom mainProgram A tape s (33+T)=dst := by
    rw [Operational.runFrom_add,setup]
  refine ⟨33+T,by omega,?_⟩
  rw [execution]
  refine ⟨dstPC,dstStatus,result,?_⟩
  have storage := runFrom_storageInvariant mainProgram A tape s ready.storage (33+T)
  rw [execution] at storage
  exact storage

end SchurFormal.MainProof
