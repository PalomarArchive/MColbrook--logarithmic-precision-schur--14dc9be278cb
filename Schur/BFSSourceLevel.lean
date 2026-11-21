module
public import Schur.BFSSourceLevelInitialization
public import Schur.BFSDyadicMidpoints
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

@[expose] def sourceLevelWork (p : Controls) (n : ℕ) (nodes : List BlockNode) : ℕ :=
  8*n*n+24*n+64+(nodes.map (fun node => parentSweepWork p node.order)).sum+512*(n+1)^3

/-- A whole concrete level, from its actual entry to active return1199, computes
the unchanged source level whenever that source computation succeeds. -/
theorem source_level_some {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (value next : State d.n) (gridBits : ℕ)
    (layout : SweepStaticLayout d) (initLayout : SweepInitializationLayout d)
    (suffixLayout : SuffixLayout d.toSuffixData)
    (partitionOutside : ∀addr,(d.cells ≤ addr ∧ addr<d.cells+4*d.n) ∨
      (d.markers ≤ addr ∧ addr ≤ d.markers+d.n) → SuffixOutside d.toSuffixData addr)
    (numeric : SweepNumerics p d.n)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 0 (by decide))
    (rep : SourceLevelState s p d horizontal value)
    (hused : value.usedEntries ≤ p.entryCap)
    (hLedger : value.usedBits=2*p.wordWidth*value.usedEntries+gridBits)
    (hRoom : 2*p.wordWidth*p.entryCap+gridBits ≤ cap)
    (hRound : ∀node ∈ value.nodes,node.order≠1 →
      let lo := if horizontal then node.cell.lowerY else node.cell.lowerX
      let hi := if horizontal then node.cell.upperY else node.cell.upperX
      realValue (roundBits p.b (realValue (roundBits p.b (lo+hi))/2))=node.cell.midpoint horizontal)
    (hSome : levelValue tape p horizontal value=some next) :
    ∃T,T ≤ sourceLevelWork p d.n value.nodes ∧
      let f := runFrom actualLevelProgram A tape s T
      f.pc=controlLabel actualLocalSplitKernel 1199 (by decide) ∧
      SourceLevelState f p d.swapOutputs horizontal next ∧
      CounterFrame actualLocalSplitKernel s f := by
  let TI := 8*d.n*d.n+24*d.n+63
  let u := runFrom actualLevelProgram A tape s TI
  obtain ⟨inv,frame⟩ := source_level_initialization A tape s p d horizontal value gridBits
    layout initLayout hpc rep hused hLedger
  obtain ⟨T,hT,fpc,fvalue,fframe⟩ := source_level_body_some A tape u p d horizontal value next gridBits
    layout suffixLayout partitionOutside numeric hRoom hRound inv hSome
  refine ⟨TI+T,?_,?_⟩
  · dsimp only [TI,sourceLevelWork]
    omega
  · rw [Operational.runFrom_add]
    exact ⟨fpc,fvalue,CounterFrame_trans actualLocalSplitKernel s u _ frame fframe⟩

end SchurFormal.BFSLevelVM
