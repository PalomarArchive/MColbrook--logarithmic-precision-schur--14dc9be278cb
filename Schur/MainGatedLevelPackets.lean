module
public import Schur.MainSourceCandidate
public import Schur.MainFailureEvents
public import Schur.MainHaltAssembly
public import Schur.GatedRangePackets
public section
namespace SchurFormal.MainProof
open MainVM Operational SubdivisionValue BFSPhysical QRFactorVM BFSLevelVM BFSRepeatVM ExplicitSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

/-- At an actual prepared level entry, absence of actual request failures gives
the exact gated source packet property. The halt bound places each observed
running candidate inside the finite failure-event horizon. -/
theorem main_gated_packets_at_level_entry {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (kd kp : ℕ) (tape : FairBitTape cap)
    (s : MachineState mainProgram) (start limit haltSteps haltBase : ℕ)
    (atState : s=execution mainProgram A kd kp tape start)
    (halt : (execution mainProgram A kd kp tape haltSteps).status=.halted haltBase)
    (haltLimit : haltSteps ≤ limit) (good : ¬mainRangeBad A kd kp limit tape)
    (p : Controls) (schedule : p=requestedSubdivisionControls n kd kp (requestedPrecision n kd kp))
    (d : SweepData) (horizontal : Bool) (value : State d.n) (gridBits : ℕ)
    (layout : SweepStaticLayout d) (initLayout : SweepInitializationLayout d)
    (numeric : SweepNumerics p d.n)
    (hpc : s.pc=mainEmbedding_9.labels 20)
    (rep : SourceLevelState (projectState (repeatEmbedding actualLocalSplitKernel).toRegisterEmbedding 0
      (projectState mainEmbedding_9.toRegisterEmbedding 20 s)) p d horizontal value)
    (hused : value.usedEntries ≤ p.entryCap)
    (hLedger : value.usedBits=2*p.wordWidth*value.usedEntries+gridBits)
    (hRoom : 2*p.wordWidth*p.entryCap+gridBits ≤ cap)
    (hRound : ∀node ∈ value.nodes,node.order≠1 →
      let lo := if horizontal then node.cell.lowerY else node.cell.lowerX
      let hi := if horizontal then node.cell.upperY else node.cell.upperX
      realValue (roundBits p.b (realValue (roundBits p.b (lo+hi))/2))=node.cell.midpoint horizontal) :
    GatedRangePackets tape p horizontal value.S value.nodes value.usedBits value.usedEntries
      (requestParameters n kd kp).zeta (requestParameters n kd kp).s := by
  subst p
  let c := requestedSubdivisionControls n kd kp (requestedPrecision n kd kp)
  let params := requestParameters n kd kp
  intro before frames node rest bits entries hp hl C hC r probe hadm hlt reserve
  have nonzero : r≠0 := by have positive:=hadm.1;omega
  have nonfull : r≠node.order := by omega
  obtain ⟨T,status,pc,precision,bitEq,request,_,_⟩ :=
    main_source_candidate_execution A tape s c d horizontal value gridBits layout initLayout numeric
      hpc rep hused hLedger hRoom hRound before frames node rest bits entries r hp hl C hC probe
      nonzero nonfull reserve
  let f := runFrom mainProgram A tape s T
  have actual : execution mainProgram A kd kp tape (start+T)=f := by
    rw [execution_eq_runFrom_initial mainProgram A kd kp tape (start+T),
      Operational.runFrom_add A tape (SchurFormal.initialState mainProgram n kd kp) start T,
      ← execution_eq_runFrom_initial mainProgram A kd kp tape start,← atState]
  have running : (execution mainProgram A kd kp tape (start+T)).status=.running := by
    rw [actual];exact status
  have beforeHalt : start+T<haltSteps := by
    by_contra h
    have stopped := execution_stable_after_halt mainProgram A kd kp tape haltSteps haltBase halt
      (start+T) (by omega)
    rw [stopped,halt] at running
    cases running
  have noFailure := no_main_range_failure_at A kd kp limit tape good (start+T) (by omega)
  rw [actual] at noFailure
  have witness := main_range_failure_witness tape (requestedPrecision n kd kp) params.ell params.mU
    params.zeta params.s f r C horizontal (node.cell.midpoint horizontal) request hadm noFailure
  have series : c.seriesCount=samplerSeriesCount params.ell params.zeta := rfl
  rw [series]
  change Gaussian.RangeSampleWitness node.order r (requestedPrecision n kd kp)
    (samplerSeriesCount params.ell params.zeta) params.ell params.mU
    (Matrix.toEuclideanCLM (n:=Fin node.order) (𝕜:=ℂ)
      (spectralCutProjector C horizontal (node.cell.midpoint horizontal)))
    params.zeta params.s (RandomWordVM.segmentTape tape bits ((node.order*r)*(params.mU+params.mU)))
  have packetStart : f.usedBits=bits := bitEq
  rw [packetStart] at witness
  exact witness

end SchurFormal.MainProof
