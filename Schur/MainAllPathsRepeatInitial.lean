module
public import Schur.MainAllPathsRepeatState
public import Schur.MainInitialAllPaths
public import Schur.MainSubdivisionProjection
public section
namespace SchurFormal.MainVM
open Operational BFSLevelVM BFSRepeatVM SubdivisionValue BFSPhysical ExplicitSchedule ControlGrowth CellSubdivision
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

theorem main_all_paths_repeat_initial {n cap : ℕ} (tape : FairBitTape cap)
    (A : Matrix (Fin n) (Fin n) ℂ) (s : MachineState mainProgram)
    (kd kp : ℕ) (hv : Valid n kd kp) (config : MainRootConfiguration (n:=n) tape s kd kp)
    (i0 : I0Memory n (requestedPrecision n kd kp) s.memory)
    (native : ∀r,s.naturals r≤mainNativeEnvelope n kd kp) :
    let b:=requestedPrecision n kd kp
    let p:=requestedSubdivisionControls n kd kp b
    let t:=subdivisionSetup s b
    let u:=projectState mainEmbedding_9.toRegisterEmbedding 0 t
    MainAllPathsRepeatReady p n (requestParameters n kd kp).D (2*(requestParameters n kd kp).mG)
      (mainNativeEnvelope n kd kp) (initializeAfter actualLocalSplitKernel u) := by
  dsimp only
  let b:=requestedPrecision n kd kp
  let p:=requestedSubdivisionControls n kd kp b
  let M:=mainNativeEnvelope n kd kp
  let t:=subdivisionSetup s b
  let u : MachineState actualSubdivisionProgram:=projectState mainEmbedding_9.toRegisterEmbedding 0 t
  let v:=initializeAfter actualLocalSplitKernel u
  let nodes : List BlockNode:=[⟨n,rootCell (mainInitialAlpha tape n kd kp) (mainInitialBeta tape n kd kp)⟩]
  have inputs:=main_subdivision_setup_inputs s n kd kp hv config.context config.heap config.entries config.cap
    config.upper config.lower config.logTwo config.pi
  have tStore:StorageInvariant t:=by
    have st:=runFrom_storageInvariant mainProgram A tape s config.storage 33
    rw [subdivisionSetup_steps A tape s b config.pc config.context.status config.context.precision] at st
    exact st
  have context : SweepContext actualLocalSplitKernel (repeatPreparedProjection v) p
      (mainRepeatData n p.magnitude 0) (levelHorizontal 0):=main_subdivision_prepared_context t n kd kp inputs
  have vStore:StorageInvariant v:=projectState_storageInvariant mainEmbedding_9.toRegisterEmbedding 0 t tStore
  have tNative:=subdivision_setup_natural_reset s b M config.context.zero native
  have uNative:∀r,u.naturals r≤M:=fun r=>tNative (mainEmbedding_9.naturals r)
  have vNative:=initialize_natural_reset actualLocalSplitKernel u M
    (by have h:=(main_envelope_basic n kd kp hv).1;omega) uNative
  have count:v.naturals 8=nodes.length:=inputs.blocks
  have entries:v.naturals 7≤p.entryCap:=by
    have equal:v.naturals 7=n*n:=inputs.entries
    rw [equal]
    change n*n≤n^3
    simpa only [pow_two] using Nat.pow_le_pow_right hv.1 (show 2≤3 by decide)
  have ledger:v.usedBits=2*p.wordWidth*(v.naturals 7)+2*(requestParameters n kd kp).mG:=by
    have equal:v.naturals 7=n*n:=inputs.entries
    rw [equal]
    exact config.bits
  have terminal:allScalar nodes=true → UpperTriangular (MultiplyVM.memoryMatrix n (v.naturals 9) v.memory):=by
    intro scalar i j ji
    have nodeOrder:=((allScalar_iff nodes).mp scalar) ⟨n,rootCell (mainInitialAlpha tape n kd kp)
      (mainInitialBeta tape n kd kp)⟩ (by simp [nodes])
    change n=1 at nodeOrder
    have hi:=i.isLt
    have hj:=j.isLt
    omega
  exact ⟨0,nodes,rfl,Nat.zero_le _,inputs.level,inputs.levels,context,
    config.partition.toMarkerPartition,count,entries,ledger,vStore,terminal,i0,vNative⟩

end SchurFormal.MainVM
