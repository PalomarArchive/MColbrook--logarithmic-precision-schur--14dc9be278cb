module
public import Schur.MainSourceRepeatState
public import Schur.MainSubdivisionProjection
public import Schur.MainInitialRun
public section
namespace SchurFormal.MainVM
open Operational BFSLevelVM BFSRepeatVM SubdivisionValue ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

theorem main_source_repeat_initial {n cap : ℕ} (tape : FairBitTape cap)
    (A Ghat : Matrix (Fin n) (Fin n) ℂ) (s : MachineState mainProgram)
    (kd kp : ℕ) (hv : Valid n kd kp) (ready : MainReadyToSubdivide tape A Ghat s kd kp) :
    let b:=requestedPrecision n kd kp
    let p:=requestedSubdivisionControls n kd kp b
    let value:=SubdivisionValue.initialState (formationInput b (requestParameters n kd kp).gamma A Ghat)
      (mainInitialAlpha tape n kd kp) (mainInitialBeta tape n kd kp)
      (mainInitialBits n kd kp+2*(requestParameters n kd kp).mG) (n*n)
    let t:=subdivisionSetup s b
    let u:=projectState mainEmbedding_9.toRegisterEmbedding 0 t
    SourceRepeatInvariant tape p value (requestParameters n kd kp).D 0 value
      (initializeAfter actualLocalSplitKernel u) := by
  dsimp only
  let b:=requestedPrecision n kd kp
  let p:=requestedSubdivisionControls n kd kp b
  let value : State n:=SubdivisionValue.initialState (formationInput b (requestParameters n kd kp).gamma A Ghat)
    (mainInitialAlpha tape n kd kp) (mainInitialBeta tape n kd kp)
    (mainInitialBits n kd kp+2*(requestParameters n kd kp).mG) (n*n)
  let t:=subdivisionSetup s b
  let u : MachineState actualSubdivisionProgram:=projectState mainEmbedding_9.toRegisterEmbedding 0 t
  let v:=initializeAfter actualLocalSplitKernel u
  have inputs:=main_subdivision_setup_inputs s n kd kp hv ready.context ready.heap ready.entries ready.cap
    ready.upper ready.lower ready.logTwo ready.pi
  have tStore : StorageInvariant t := by
    have h:=runFrom_storageInvariant mainProgram A tape s ready.storage 33
    rw [subdivisionSetup_steps A tape s b ready.pc ready.context.status ready.context.precision] at h
    exact h
  have vStore : StorageInvariant v:=projectState_storageInvariant mainEmbedding_9.toRegisterEmbedding 0 t tStore
  have represented : SourceLevelState (repeatPreparedProjection v) p
      (mainRepeatData n p.magnitude 0) (levelHorizontal 0) value := by
    refine ⟨main_subdivision_prepared_context t n kd kp inputs,?_,?_,?_,?_,?_,?_,
      main_subdivision_prepared_storage t tStore⟩
    · exact ready.partition
    · exact ready.schur
    · exact ready.basis
    · exact ready.bits
    · exact inputs.entries
    · exact inputs.blocks
  exact ⟨rfl,represented,inputs.level,inputs.levels,LevelPrefix.initial,vStore⟩

end SchurFormal.MainVM
