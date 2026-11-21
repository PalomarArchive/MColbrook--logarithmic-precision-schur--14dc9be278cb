module
public import Schur.MainSubdivisionSetupInputs
public import Schur.BFSRepeatPhases
public import Schur.BFSSweepContext
public import Schur.QRStorageFrame
public section
namespace SchurFormal.MainVM
open Operational BFSLevelVM SubdivisionValue NativeControl NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000
set_option linter.unusedSimpArgs false

@[expose] noncomputable def mainPreparedLevelState (s : MachineState mainProgram) :
    MachineState actualLevelProgram :=
  projectState (BFSRepeatVM.repeatEmbedding actualLocalSplitKernel).toRegisterEmbedding 0
    (BFSRepeatVM.levelEntryAfter actualLocalSplitKernel
      (BFSRepeatVM.initializeAfter actualLocalSplitKernel
        (projectState mainEmbedding_9.toRegisterEmbedding 0 s)))

theorem main_subdivision_prepared_context (s : MachineState mainProgram) (n kd kp : ℕ)
    (inputs : MainSubdivisionInputs s n kd kp) :
    SweepContext actualLocalSplitKernel (mainPreparedLevelState s)
      (requestedSubdivisionControls n kd kp (requestedPrecision n kd kp))
      (mainSweepData n (magnitudeR (requestParameters n kd kp)) false false) false := by
  let f:=mainPreparedLevelState s
  refine ⟨⟨inputs.context.status,inputs.context.precision,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  · have h : f.naturals 0=s.naturals (mainN 0) := by
      rfl
    exact h.trans inputs.order
  · have h : f.naturals 9=s.naturals (mainN 9) := by
      rfl
    exact h.trans inputs.schur
  · have h : f.naturals 10=s.naturals (mainN 10) := by
      rfl
    exact h.trans inputs.frame
  · have h : f.naturals 11=s.naturals (mainN 11) := by
      rfl
    exact h.trans inputs.markers
  · have h : f.naturals 26=s.naturals (mainN 26) := by
      rfl
    exact h.trans inputs.scratch
  · have h : f.naturals 52=s.naturals (mainN 52) := by
      rfl
    exact h.trans inputs.left
  · have h : f.naturals 53=s.naturals (mainN 53) := by
      rfl
    exact h.trans inputs.raw
  · have h : f.naturals 54=s.naturals (mainN 54) := by
      rfl
    exact h.trans inputs.basis
  · have h : f.naturals 55=s.naturals (mainN 55) := by
      rfl
    exact h.trans inputs.newBasis
  · have h : f.naturals 56=s.naturals (mainN 56) := by
      rfl
    exact h.trans inputs.adjoint
  · rfl
  · rfl
  · rfl
  · rfl
  · exact inputs.lower
  · exact inputs.upper
  · have h : f.naturals 12=s.naturals (mainN 12) := by
      rfl
    exact h.trans inputs.snapshot
  · have h : f.naturals 13=s.naturals (mainN 13) := by
      rfl
    exact h.trans inputs.cells
  · have h : f.naturals 14=s.naturals (mainN 14) := by
      rfl
    exact h.trans inputs.compact
  · have h : f.naturals 15=s.naturals (mainN 15) := by
      rfl
    exact h.trans inputs.localBasis
  · have h : f.naturals 16=s.naturals (mainN 16) := by
      rfl
    exact h.trans inputs.workspace
  · have h : f.naturals 17=s.naturals (mainN 17) := by
      rfl
    exact h.trans inputs.entryCap
  · have h : f.naturals 18=s.naturals (mainN 18) := by
      rfl
    exact h.trans inputs.count
  · have h : f.naturals 19=s.naturals (mainN 19) := by
      rfl
    exact h.trans inputs.width
  · have h : f.naturals 20=s.naturals (mainN 20) := by
      rfl
    exact h.trans inputs.terms
  · have h : f.naturals 21=s.naturals (mainN 21) := by
      rfl
    exact h.trans inputs.ell
  · have hlevel : (projectState mainEmbedding_9.toRegisterEmbedding 0 s).naturals 58=0:=inputs.level
    change s.naturals (mainN 58)%2=0
    rw [inputs.level]
  · exact inputs.realTwo
  · exact inputs.realZero
  · exact inputs.realOne
  · exact inputs.logTwo
  · exact inputs.pi

theorem main_subdivision_prepared_counters (s : MachineState mainProgram) (n kd kp : ℕ)
    (inputs : MainSubdivisionInputs s n kd kp) :
    (mainPreparedLevelState s).naturals 7=n*n ∧
    (mainPreparedLevelState s).naturals 8=1 ∧
    (mainPreparedLevelState s).naturals 58=0 ∧
    (mainPreparedLevelState s).naturals 59=(requestParameters n kd kp).D := by
  refine ⟨?_,?_,?_,?_⟩
  · have h : (mainPreparedLevelState s).naturals 7=s.naturals (mainN 7) := by
      rfl
    exact h.trans inputs.entries
  · have h : (mainPreparedLevelState s).naturals 8=s.naturals (mainN 8) := by
      rfl
    exact h.trans inputs.blocks
  · have h : (mainPreparedLevelState s).naturals 58=s.naturals (mainN 58) := by
      rfl
    exact h.trans inputs.level
  · have h : (mainPreparedLevelState s).naturals 59=s.naturals (mainN 59) := by
      rfl
    exact h.trans inputs.levels

theorem main_subdivision_prepared_storage (s : MachineState mainProgram) (storage : StorageInvariant s) :
    StorageInvariant (mainPreparedLevelState s) := by
  apply projectState_storageInvariant
  have h:=projectState_storageInvariant mainEmbedding_9.toRegisterEmbedding 0 s storage
  exact h

theorem main_subdivision_first_level_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState mainProgram) (n kd kp : ℕ)
    (inputs : MainSubdivisionInputs s n kd kp)
    (notScalar : n≠1) (depth : 0<(requestParameters n kd kp).D) :
    let u:=projectState mainEmbedding_9.toRegisterEmbedding 0 s
    runFrom actualSubdivisionProgram A tape u 8=
      BFSRepeatVM.levelEntryAfter actualLocalSplitKernel
        (BFSRepeatVM.initializeAfter actualLocalSplitKernel u) := by
  dsimp only
  let k:=actualLocalSplitKernel
  let u : MachineState (BFSRepeatVM.repeatProgram k):=projectState mainEmbedding_9.toRegisterEmbedding 0 s
  let v:=BFSRepeatVM.initializeAfter k u
  let w:=BFSRepeatVM.scalarTestAfter k v
  let x:=BFSRepeatVM.depthTestAfter k w
  have first:=BFSRepeatVM.initialize_steps k A tape u rfl inputs.context.status
  have scalar:v.naturals 8≠v.naturals 0:=by
    change s.naturals (mainN 8)≠s.naturals (mainN 0)
    rw [inputs.blocks,inputs.order]
    exact Ne.symm notScalar
  have second:=BFSRepeatVM.scalar_test_steps k A tape v rfl inputs.context.status
  have wpc:w.pc=BFSRepeatVM.repeatLabel k 5 (by decide):=by
    simp [w,BFSRepeatVM.scalarTestAfter,scalar]
  have below:w.naturals 58<w.naturals 59:=by
    change s.naturals (mainN 58)<s.naturals (mainN 59)
    rw [inputs.level,inputs.levels]
    exact depth
  have third:=BFSRepeatVM.depth_test_steps k A tape w wpc inputs.context.status
  have xpc:x.pc=BFSRepeatVM.repeatLabel k 6 (by decide):=by
    simp [x,BFSRepeatVM.depthTestAfter,below]
  have two:x.naturals 29=2:=by rfl
  have fourth:=BFSRepeatVM.level_entry_steps k A tape x xpc inputs.context.status two
  change runFrom (BFSRepeatVM.repeatProgram k) A tape u (4+(1+(1+2)))=BFSRepeatVM.levelEntryAfter k v
  rw [runFrom_add,first,runFrom_add,second,runFrom_add,third,fourth]
  rfl

end SchurFormal.MainVM

