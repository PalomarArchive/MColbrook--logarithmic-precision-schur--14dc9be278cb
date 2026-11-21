module
public import Schur.BFSSourceLevel
public import Schur.BFSSourceStateFrame
public import Schur.BFSRepeatPhases
public import Schur.QRSubroutineCall
public section
namespace SchurFormal.BFSRepeatVM
open SchurFormal.Operational SubdivisionValue BFSPhysical BFSLevelVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem repeat_level_some {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualSubdivisionProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (value next : State d.n) (gridBits : ℕ)
    (layout : SweepStaticLayout d) (initLayout : SweepInitializationLayout d)
    (suffixLayout : SuffixLayout d.toSuffixData)
    (partitionOutside : ∀addr,(d.cells ≤ addr ∧ addr<d.cells+4*d.n) ∨
      (d.markers ≤ addr ∧ addr ≤ d.markers+d.n) → SuffixOutside d.toSuffixData addr)
    (numeric : SweepNumerics p d.n)
    (hpc : s.pc=(repeatEmbedding actualLocalSplitKernel).labels 0)
    (rep : SourceLevelState (projectState (repeatEmbedding actualLocalSplitKernel).toRegisterEmbedding 0 s)
      p d horizontal value) (storage : StorageInvariant s)
    (hused : value.usedEntries ≤ p.entryCap)
    (hLedger : value.usedBits=2*p.wordWidth*value.usedEntries+gridBits)
    (hRoom : 2*p.wordWidth*p.entryCap+gridBits ≤ cap)
    (hRound : ∀node ∈ value.nodes,node.order≠1 →
      let lo := if horizontal then node.cell.lowerY else node.cell.lowerX
      let hi := if horizontal then node.cell.upperY else node.cell.upperX
      realValue (roundBits p.b (realValue (roundBits p.b (lo+hi))/2))=node.cell.midpoint horizontal)
    (hSome : levelValue tape p horizontal value=some next) :
    ∃T,T ≤ sourceLevelWork p d.n value.nodes ∧
      let t := runFrom actualSubdivisionProgram A tape s T
      t.pc=(repeatEmbedding actualLocalSplitKernel).labels (controlLabel actualLocalSplitKernel 1199 (by decide)) ∧
      t.status=.running ∧
      SourceLevelState (projectState (repeatEmbedding actualLocalSplitKernel).toRegisterEmbedding 0 t)
        p d.swapOutputs horizontal next ∧
      t.naturals 58=s.naturals 58 ∧ t.naturals 59=s.naturals 59 ∧ StorageInvariant t := by
  let e := repeatEmbedding actualLocalSplitKernel
  let u := projectState e.toRegisterEmbedding 0 s
  obtain ⟨T,hT,pc,nextRep,counters⟩ := source_level_some A tape u p d horizontal value next gridBits
    layout initLayout suffixLayout partitionOutside numeric rfl rep hused hLedger hRoom hRound hSome
  let src := runFrom actualLevelProgram A tape u T
  let t := runFrom actualSubdivisionProgram A tape s T
  obtain ⟨tpc,ts,tm,tp,tb,tr,tn,_,_⟩ := kernel_subroutine_call e
    (controlLabel actualLocalSplitKernel 1199 (by decide)) 30 (level_code_1199 actualLocalSplitKernel)
    (fun _ hp=>hp) A tape s T hpc ⟨pc,nextRep.context.status⟩
  have tStore := runFrom_storageInvariant actualSubdivisionProgram A tape s storage T
  have projectedStore := projectState_storageInvariant e.toRegisterEmbedding 0 t tStore
  have result : SourceLevelState (projectState e.toRegisterEmbedding 0 t) p d.swapOutputs horizontal next := by
    apply SourceLevelState.state_frame src _ p d.swapOutputs horizontal next nextRep ts tp tb tm
      (fun r=>tn r) (fun r=>tr r) projectedStore
  refine ⟨T,hT,tpc,ts,result,?_,?_,tStore⟩
  · exact (tn 58).trans counters.1
  · exact (tn 59).trans counters.2

end SchurFormal.BFSRepeatVM
