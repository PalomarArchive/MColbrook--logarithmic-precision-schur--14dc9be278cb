module
public import Schur.BFSSourceLevelCandidate
public import Schur.BFSRepeatPhases
public section
namespace SchurFormal.BFSRepeatVM
open SchurFormal.Operational SubdivisionValue BFSPhysical QRFactorVM BFSLevelVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
local instance : NeZero actualSubdivisionProgram.realRegisters := ⟨by change (224:ℕ)≠0;decide⟩

theorem source_repeat_candidate_execution {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualSubdivisionProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (value : State d.n) (gridBits : ℕ)
    (layout : SweepStaticLayout d) (initLayout : SweepInitializationLayout d)
    (numeric : SweepNumerics p d.n)
    (hpc : s.pc=(repeatEmbedding actualLocalSplitKernel).labels 0)
    (rep : SourceLevelState (projectState (repeatEmbedding actualLocalSplitKernel).toRegisterEmbedding 0 s) p d horizontal value)
    (hused : value.usedEntries ≤ p.entryCap)
    (hLedger : value.usedBits=2*p.wordWidth*value.usedEntries+gridBits)
    (hRoom : 2*p.wordWidth*p.entryCap+gridBits ≤ cap)
    (hRound : ∀node ∈ value.nodes,node.order≠1 →
      let lo := if horizontal then node.cell.lowerY else node.cell.lowerX
      let hi := if horizontal then node.cell.upperY else node.cell.upperX
      realValue (roundBits p.b (realValue (roundBits p.b (lo+hi))/2))=node.cell.midpoint horizontal)
    (before : List BlockNode) (frames : List FrameData) (node : BlockNode) (rest : List BlockNode)
    (bits entries r : ℕ)
    (hPrefix : BlockPrefix tape p horizontal value.S value.nodes value.usedBits value.usedEntries
      before frames (node::rest) bits entries)
    (hLarge : 1<node.order) (C : Matrix (Fin node.order) (Fin node.order) ℂ)
    (hExtract : extractBlockValue value.S (before.map BlockNode.order).sum node.order=some C)
    (probe : localRankValue p.b p.newtonCount p.magnitude horizontal (node.cell.midpoint horizontal) C=some r)
    (hzero : r≠0) (hfull : r≠node.order) (hFit : entries+node.order*r ≤ p.entryCap) :
    ∃T,
      let t := runFrom actualSubdivisionProgram A tape s T
      t.pc=(repeatEmbedding actualLocalSplitKernel).labels ((numericalEmbedding actualLocalSplitKernel).labels 3219) ∧ t.status=.running ∧
      t.precision=some p.b ∧ t.usedBits=bits ∧
      t.naturals 192=node.order ∧ t.naturals 193=d.compact ∧ t.naturals 196=r ∧
      t.naturals 207=(if horizontal then 1 else 0) ∧ realValue (t.reals 160)=node.cell.midpoint horizontal ∧
      t.naturals 82=node.order ∧ t.naturals 83=r ∧ t.naturals 80=entries+node.order*r ∧
      t.naturals 80 ≤ t.naturals 73 ∧ factorMemoryMatrix node.order t.memory d.compact=C := by
  let e := repeatEmbedding actualLocalSplitKernel
  let u := projectState e.toRegisterEmbedding 0 s
  obtain ⟨T,pc,status,precision,bitEq,order,input,rank,orient,cut,rows,cols,reserve,fit,Ceq⟩ :=
    source_level_candidate_execution A tape u p d horizontal value gridBits layout initLayout numeric
      rfl rep hused hLedger hRoom hRound before frames node rest bits entries r hPrefix hLarge C
      hExtract probe hzero hfull hFit
  let src := runFrom actualLevelProgram A tape u T
  let t := runFrom actualSubdivisionProgram A tape s T
  have avoid := runFrom_prefix_avoids_halt A tape u T status
    (controlLabel actualLocalSplitKernel 1199 (by decide)) 30 (level_code_1199 actualLocalSplitKernel)
  have rel := projectState_relation e.toRegisterEmbedding 0 s hpc
  have lift := runFrom_subroutine e A tape u s rel T (fun i hi _=>avoid i hi)
  have natural (i : Fin 256) : t.naturals i=src.naturals i := by
    have h:=lift.2.2.1 i
    have address : e.naturals i=i := by apply Fin.ext;change 0+i.val=i.val;omega
    rw [address] at h
    exact h
  have real (i : Fin 224) : t.reals i=src.reals i := by
    have h:=lift.2.1 i
    have address : e.reals i=i := by apply Fin.ext;change 0+i.val=i.val;omega
    rw [address] at h
    exact h
  have memory : t.memory=src.memory := lift.2.2.2.1
  refine ⟨T,lift.1.trans (congrArg e.labels pc),lift.2.2.2.2.2.2.trans status,
    lift.2.2.2.2.1.trans precision,lift.2.2.2.2.2.1.trans bitEq,
    (natural 192).trans order,(natural 193).trans input,(natural 196).trans rank,
    (natural 207).trans orient,(congrArg realValue (real 160)).trans cut,
    (natural 82).trans rows,(natural 83).trans cols,(natural 80).trans reserve,
    (natural 80).trans_le (fit.trans_eq (natural 73).symm),?_⟩
  change factorMemoryMatrix node.order t.memory d.compact=C
  rw [memory]
  exact Ceq

end SchurFormal.BFSRepeatVM
