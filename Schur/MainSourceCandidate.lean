module
public import Schur.BFSSourceRepeatCandidate
public import Schur.BFSRequestLocations
public import Schur.MainRangeRequests
public section
namespace SchurFormal.MainProof
open MainVM Operational SubdivisionValue BFSPhysical QRFactorVM BFSLevelVM BFSRepeatVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem main_source_candidate_execution {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState mainProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (value : State d.n) (gridBits : ℕ)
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
      let t := runFrom mainProgram A tape s T
      t.status=.running ∧ t.pc=mainEmbedding_9.labels 4439 ∧ t.precision=some p.b ∧
      t.usedBits=bits ∧
      mainRangeRequest t=some (rangeRequestOfData r C horizontal (node.cell.midpoint horizontal)) ∧
      t.naturals (mainN 80)=entries+node.order*r ∧
      t.naturals (mainN 80) ≤ t.naturals (mainN 73) := by
  let e := mainEmbedding_9
  let u := projectState e.toRegisterEmbedding 20 s
  obtain ⟨T,pc,status,precision,bitEq,order,input,rank,orient,cut,rows,cols,reserve,fit,Ceq⟩ :=
    source_repeat_candidate_execution A tape u p d horizontal value gridBits layout initLayout numeric
      rfl rep hused hLedger hRoom hRound before frames node rest bits entries r hPrefix hLarge C
      hExtract probe hzero hfull hFit
  let src := runFrom actualSubdivisionProgram A tape u T
  let t := runFrom mainProgram A tape s T
  have avoid := runFrom_prefix_avoids_halt A tape u T status
    (repeatLabel actualLocalSplitKernel 19 (by decide)) 30 (repeat_code_19 actualLocalSplitKernel)
  have rel := projectState_relation e.toRegisterEmbedding 20 s hpc
  have lift := runFrom_subroutine e A tape u s rel T (fun i hi _=>avoid i hi)
  have natural (i : Fin 256) :
      t.naturals (mainN ⟨i.val,by have:=i.isLt;omega⟩)=src.naturals i := by
    have h:=lift.2.2.1 i
    have address : e.naturals i=mainN ⟨i.val,by have:=i.isLt;omega⟩ := by
      apply Fin.ext
      change 0+i.val=i.val
      omega
    rw [address] at h
    exact h
  have real (i : Fin 224) :
      t.reals (mainR ⟨i.val,by have:=i.isLt;omega⟩)=src.reals i := by
    have h:=lift.2.1 i
    have address : e.reals i=mainR ⟨i.val,by have:=i.isLt;omega⟩ := by
      apply Fin.ext
      change 0+i.val=i.val
      omega
    rw [address] at h
    exact h
  have memory : t.memory=src.memory := lift.2.2.2.1
  have tStatus : t.status=.running := lift.2.2.2.2.2.2.trans status
  have tPC : t.pc=e.labels 4439 := by
    apply lift.1.trans
    change e.labels (runFrom actualSubdivisionProgram A tape u T).pc=e.labels 4439
    rw [pc,actual_repeat_request_location]
  have tOrder : t.naturals (mainN 192)=node.order := (natural 192).trans order
  have tInput : t.naturals (mainN 193)=d.compact := (natural 193).trans input
  have tRank : t.naturals (mainN 196)=r := (natural 196).trans rank
  have tOrient : t.naturals (mainN 207)=if horizontal then 1 else 0 := (natural 207).trans orient
  have tHorizontal : decide (t.naturals (mainN 207)=1)=horizontal := by
    rw [tOrient]
    cases horizontal <;> decide
  have tCut : realValue (t.reals (mainR 160))=node.cell.midpoint horizontal :=
    (congrArg realValue (real 160)).trans cut
  have tC : factorMemoryMatrix node.order t.memory d.compact=C := by
    rw [memory]
    exact Ceq
  have request := main_range_request_at_descriptor t tStatus tPC
  rw [tOrder,tInput,tRank,tHorizontal,tCut,tC] at request
  exact ⟨T,tStatus,tPC,lift.2.2.2.2.1.trans precision,lift.2.2.2.2.2.1.trans bitEq,request,
    (natural 80).trans reserve,(natural 80).trans_le (fit.trans_eq (natural 73).symm)⟩

end SchurFormal.MainProof
