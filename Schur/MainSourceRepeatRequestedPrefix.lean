module
public import Schur.MainSourceRepeatInitial
public import Schur.MainSourceRepeatPrefixEntry
public import Schur.MainSourceRepeatDomain
public section
namespace SchurFormal.MainVM
open Operational BFSLevelVM BFSRepeatVM SubdivisionValue ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

theorem main_requested_repeat_prefix {n cap : ℕ} (tape : FairBitTape cap)
    (A Ghat : Matrix (Fin n) (Fin n) ℂ) (s : MachineState mainProgram)
    (kd kp : ℕ) (hv : Valid n kd kp) (ready : MainReadyToSubdivide tape A Ghat s kd kp)
    (room : 2*(requestParameters n kd kp).mU*n^3+2*(requestParameters n kd kp).mG≤cap)
    (j : ℕ) (value : State n)
    (path : LevelPrefix tape (requestedSubdivisionControls n kd kp (requestedPrecision n kd kp))
      (mainSourceInitialState tape
        (formationInput (requestedPrecision n kd kp) (requestParameters n kd kp).gamma A Ghat) kd kp) j value)
    (before : j<(requestParameters n kd kp).D) (nonscalar : allScalar value.nodes=false) :
    let b:=requestedPrecision n kd kp
    let p:=requestedSubdivisionControls n kd kp b
    let t:=subdivisionSetup s b
    let u:=projectState mainEmbedding_9.toRegisterEmbedding 0 t
    ∃T≤j*sourceRepeatLevelBudget p n+8,
      let out:=runFrom actualSubdivisionProgram A tape u T
      out.pc=(repeatEmbedding actualLocalSplitKernel).labels 0 ∧ out.status=.running ∧
      SourceLevelState (projectState (repeatEmbedding actualLocalSplitKernel).toRegisterEmbedding 0 out)
        p (mainRepeatData n p.magnitude j) (levelHorizontal j) value ∧
      out.naturals 58=j ∧ out.naturals 59=(requestParameters n kd kp).D ∧ StorageInvariant out := by
  dsimp only
  let b:=requestedPrecision n kd kp
  let p:=requestedSubdivisionControls n kd kp b
  let M0:=formationInput b (requestParameters n kd kp).gamma A Ghat
  let initial:=mainSourceInitialState tape M0 kd kp
  let t:=subdivisionSetup s b
  let u : MachineState actualSubdivisionProgram:=projectState mainEmbedding_9.toRegisterEmbedding 0 t
  let v:=initializeAfter actualLocalSplitKernel u
  have inv : SourceRepeatInvariant tape p initial (requestParameters n kd kp).D 0 initial v:=
    main_source_repeat_initial tape A Ghat s kd kp hv ready
  have counter:=main_source_initial_counter tape M0 kd kp hv
  have rounding:=main_source_prefix_rounded_midpoints tape M0 kd kp hv
  have numeric:=main_requested_sweep_numerics n kd kp b hv le_rfl
  obtain ⟨T,hT,pc,hs,rep,level,depth,store⟩:=main_source_repeat_prefix_entry A tape p initial
    (requestParameters n kd kp).D (2*(requestParameters n kd kp).mG) hv.1 v inv numeric counter room rounding
    j value path before nonscalar
  have init : runFrom actualSubdivisionProgram A tape u 4=v:=
    initialize_steps actualLocalSplitKernel A tape u rfl ready.context.status
  refine ⟨4+T,?_,?_⟩
  · change 4+T≤j*sourceRepeatLevelBudget p n+8
    have bound:T≤j*sourceRepeatLevelBudget p n+4:=hT
    omega
  rw [runFrom_add,init]
  exact ⟨pc,hs,rep,level,depth,store⟩

end SchurFormal.MainVM
