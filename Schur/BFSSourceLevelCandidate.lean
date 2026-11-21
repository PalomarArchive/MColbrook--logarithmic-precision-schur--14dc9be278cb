module
public import Schur.BFSSourceCandidateHook
public import Schur.BFSSourceLevelInitialization
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical QRFactorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
local instance : NeZero actualLevelProgram.realRegisters := ⟨by change (224:ℕ)≠0;decide⟩

theorem source_level_candidate_execution {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (value : State d.n) (gridBits : ℕ)
    (layout : SweepStaticLayout d) (initLayout : SweepInitializationLayout d)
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
    (before : List BlockNode) (frames : List FrameData) (node : BlockNode) (rest : List BlockNode)
    (bits entries r : ℕ)
    (hPrefix : BlockPrefix tape p horizontal value.S value.nodes value.usedBits value.usedEntries
      before frames (node::rest) bits entries)
    (hLarge : 1<node.order) (C : Matrix (Fin node.order) (Fin node.order) ℂ)
    (hExtract : extractBlockValue value.S (before.map BlockNode.order).sum node.order=some C)
    (probe : localRankValue p.b p.newtonCount p.magnitude horizontal (node.cell.midpoint horizontal) C=some r)
    (hzero : r≠0) (hfull : r≠node.order) (hFit : entries+node.order*r ≤ p.entryCap) :
    ∃T,
      let t := runFrom actualLevelProgram A tape s T
      t.pc=(numericalEmbedding actualLocalSplitKernel).labels 3219 ∧ t.status=.running ∧
      t.precision=some p.b ∧ t.usedBits=bits ∧
      t.naturals 192=node.order ∧ t.naturals 193=d.compact ∧ t.naturals 196=r ∧
      t.naturals 207=(if horizontal then 1 else 0) ∧ realValue (t.reals 160)=node.cell.midpoint horizontal ∧
      t.naturals 82=node.order ∧ t.naturals 83=r ∧ t.naturals 80=entries+node.order*r ∧
      t.naturals 80 ≤ t.naturals 73 ∧ factorMemoryMatrix node.order t.memory d.compact=C := by
  let TI := 8*d.n*d.n+24*d.n+63
  let u := runFrom actualLevelProgram A tape s TI
  obtain ⟨initial,_⟩ := source_level_initialization A tape s p d horizontal value gridBits layout initLayout
    hpc rep hused hLedger
  obtain ⟨T,_,observation⟩ := source_block_candidate_execution A tape u p d horizontal value.S value.Q
    value.nodes gridBits value.usedBits value.usedEntries layout numeric hRoom hRound initial
    before frames node rest bits entries r hPrefix hLarge C hExtract probe hzero hfull hFit
  refine ⟨TI+T,?_⟩
  rw [Operational.runFrom_add]
  exact observation

end SchurFormal.BFSLevelVM
