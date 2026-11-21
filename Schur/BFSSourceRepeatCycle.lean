module
public import Schur.BFSSourceRepeatCall
public import Schur.BFSSourceRepeatRetarget
public import Schur.BFSRepeatLevelEntry
public section
namespace SchurFormal.BFSRepeatVM
open Operational BFSLevelVM SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

theorem repeat_patched_return_steps {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState actualSubdivisionProgram)
    (hpc : s.pc=repeatLabel actualLocalSplitKernel 1219 (by decide))
    (hs : s.status=.running) :
    runFrom actualSubdivisionProgram A tape s 1=
      {s with pc:=repeatLabel actualLocalSplitKernel 10 (by decide)} := by
  have code : actualSubdivisionProgram.code s.pc=
      .jump (repeatLabel actualLocalSplitKernel 10 (by decide)) := by
    rw [hpc]
    exact repeat_call_return actualLocalSplitKernel
  apply MultiplyVM.state_ext
  all_goals simp [runFrom,transition,hs,code]

theorem repeat_level_cycle_some {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualSubdivisionProgram) (p : Controls) (d : SweepData)
    (value next : State d.n) (j gridBits : ℕ)
    (layout : SweepStaticLayout d) (initLayout : SweepInitializationLayout d)
    (suffixLayout : SuffixLayout d.toSuffixData)
    (partitionOutside : ∀addr,(d.cells≤addr ∧ addr<d.cells+4*d.n) ∨
      (d.markers≤addr ∧ addr≤d.markers+d.n) → SuffixOutside d.toSuffixData addr)
    (numeric : SweepNumerics p d.n)
    (hpc : s.pc=repeatLabel actualLocalSplitKernel 4 (by decide))
    (rep : SourceLevelState (repeatPreparedProjection s) p d (levelHorizontal j) value)
    (storage : StorageInvariant s) (hlevel : s.naturals 58=j)
    (below : j<s.naturals 59)
    (hused : value.usedEntries≤p.entryCap)
    (hLedger : value.usedBits=2*p.wordWidth*value.usedEntries+gridBits)
    (hRoom : 2*p.wordWidth*p.entryCap+gridBits≤cap)
    (hRound : ∀node∈value.nodes,node.order≠1 →
      let horizontal:=levelHorizontal j
      let lo:=if horizontal then node.cell.lowerY else node.cell.lowerX
      let hi:=if horizontal then node.cell.upperY else node.cell.upperX
      realValue (roundBits p.b (realValue (roundBits p.b (lo+hi))/2))=node.cell.midpoint horizontal)
    (nonscalar : allScalar value.nodes=false)
    (success : levelValue tape p (levelHorizontal j) value=some next) :
    ∃T≤sourceLevelWork p d.n value.nodes+7,
      let out:=runFrom actualSubdivisionProgram A tape s T
      out.pc=repeatLabel actualLocalSplitKernel 4 (by decide) ∧
      SourceLevelState (repeatPreparedProjection out) p d.swapOutputs (levelHorizontal (j+1)) next ∧
      out.naturals 58=j+1 ∧ out.naturals 59=s.naturals 59 ∧ StorageInvariant out := by
  let k:=actualLocalSplitKernel
  let v : MachineState actualSubdivisionProgram:=levelEntryAfter k s
  have status:s.status=.running:=rep.context.status
  have two:s.naturals 29=2:=rep.context.two
  have selected:s.naturals 8≠s.naturals 0:=by
    intro eq
    have nodes:s.naturals 8=value.nodes.length:=rep.count
    have order:s.naturals 0=d.n:=rep.context.order
    have scalar:allScalar value.nodes=true:=
      (positive_partition_allScalar_iff value.nodes d.n rep.partition.positive rep.partition.order_sum).2
        (by omega)
    rw [nonscalar] at scalar
    cases scalar
  have entry:=repeat_level_control_entry k A tape s hpc status selected (by omega) two
  have actualEntry : runFrom actualSubdivisionProgram A tape s 4=v:=entry
  obtain ⟨T,hT,tpc,ts,tr,level,depth,tStore⟩:=repeat_level_some A tape v p d (levelHorizontal j)
    value next gridBits layout initLayout suffixLayout partitionOutside numeric rfl rep storage
    hused hLedger hRoom hRound success
  let t : MachineState actualSubdivisionProgram:=runFrom actualSubdivisionProgram A tape v T
  let q : MachineState actualSubdivisionProgram:={t with pc:=repeatLabel k 10 (by decide)}
  have currentPC : t.pc=repeatLabel actualLocalSplitKernel 1219 (by decide):=tpc
  have currentStatus : t.status=.running:=ts
  have jump:runFrom actualSubdivisionProgram A tape t 1=q:=
    repeat_patched_return_steps A tape t currentPC currentStatus
  have qrep : SourceLevelState (projectState (repeatEmbedding k).toRegisterEmbedding 0 q)
      p d.swapOutputs (levelHorizontal j) next:=tr
  have qStore:StorageInvariant q:=tStore
  have qlevel:q.naturals 58=j:=level.trans hlevel
  have resume:=continue_steps k A tape q rfl ts qrep.context.zero qrep.context.one qrep.context.flag
  have actualResume : runFrom actualSubdivisionProgram A tape q 2=continueAfter k q:=resume
  have result:=repeat_continue_retarget q p d.swapOutputs (levelHorizontal j) next j qrep qlevel qStore
  have execution:runFrom actualSubdivisionProgram A tape s (4+(T+(1+2)))=continueAfter k q:=by
    rw [runFrom_add,actualEntry,runFrom_add,runFrom_add,jump,actualResume]
  refine ⟨4+(T+(1+2)),by omega,?_⟩
  rw [execution]
  refine ⟨rfl,result,?_,depth,?_⟩
  · change q.naturals 58+1=j+1
    rw [qlevel]
  · exact qStore

end SchurFormal.BFSRepeatVM
