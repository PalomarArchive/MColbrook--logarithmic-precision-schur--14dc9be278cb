module
public import Schur.MainSourceRepeatInitial
public import Schur.MainSourceRepeatController
public import Schur.MainSourceRepeatDomain
public section
namespace SchurFormal.MainVM
open Operational BFSLevelVM BFSRepeatVM SubdivisionValue ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2600000

theorem main_requested_repeat_some {n cap : ℕ} (tape : FairBitTape cap)
    (A Ghat : Matrix (Fin n) (Fin n) ℂ) (s : MachineState mainProgram)
    (kd kp : ℕ) (hv : Valid n kd kp) (ready : MainReadyToSubdivide tape A Ghat s kd kp)
    (room : 2*(requestParameters n kd kp).mU*n^3+2*(requestParameters n kd kp).mG≤cap)
    (final : State n)
    (success : runSubdivision tape (requestedSubdivisionControls n kd kp (requestedPrecision n kd kp))
      (requestParameters n kd kp).D
      (formationInput (requestedPrecision n kd kp) (requestParameters n kd kp).gamma A Ghat)
      (mainInitialAlpha tape n kd kp) (mainInitialBeta tape n kd kp)
      (mainInitialBits n kd kp+2*(requestParameters n kd kp).mG) (n*n)=some final) :
    let b:=requestedPrecision n kd kp
    let p:=requestedSubdivisionControls n kd kp b
    let initial:=mainSourceInitialState tape (formationInput b (requestParameters n kd kp).gamma A Ghat) kd kp
    let t:=subdivisionSetup s b
    let u:=projectState mainEmbedding_9.toRegisterEmbedding 0 t
    ∃T≤(requestParameters n kd kp).D*sourceRepeatLevelBudget p n+5,
      let out:=runFrom actualSubdivisionProgram A tape u T
      out.pc=repeatLabel actualLocalSplitKernel 19 (by decide) ∧ out.status=.running ∧ out.naturals 23=0 ∧
        ∃last q,SourceRepeatInvariant tape p initial (requestParameters n kd kp).D last final q ∧
          out={q with pc:=repeatLabel actualLocalSplitKernel 19 (by decide)} := by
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
  obtain ⟨T,hT,pc,hs,flag,origin⟩:=main_source_repeat_some A tape p initial final
    (requestParameters n kd kp).D (2*(requestParameters n kd kp).mG) hv.1 v inv numeric counter room rounding success
  have init : runFrom actualSubdivisionProgram A tape u 4=v:=
    initialize_steps actualLocalSplitKernel A tape u rfl ready.context.status
  refine ⟨4+T,?_,?_⟩
  · change 4+T≤(requestParameters n kd kp).D*sourceRepeatLevelBudget p n+5
    have bound:T≤(requestParameters n kd kp).D*sourceRepeatLevelBudget p n+1:=hT
    omega
  rw [runFrom_add,init]
  exact ⟨pc,hs,flag,origin⟩

end SchurFormal.MainVM
