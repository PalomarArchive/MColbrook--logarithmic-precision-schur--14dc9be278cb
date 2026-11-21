module
public import Schur.BFSPreparedRequestOrder
public import Schur.BFSLoadedNumericalRefinement
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical QRFactorVM CellStorage
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
local instance : NeZero actualLevelProgram.realRegisters := ⟨by change (224:ℕ)≠0;decide⟩

theorem loaded_request_prefix {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (S Q : Matrix (Fin d.n) (Fin d.n) ℂ) (old : List BlockNode)
    (frames : List FrameData) (node : BlockNode) (rest : List BlockNode) (offset r : ℕ)
    (C : Matrix (Fin node.order) (Fin node.order) ℂ)
    (ctx : SweepContext actualLocalSplitKernel s p d horizontal)
    (rep : SweepMemory s.memory d.buffers S Q old frames (node::rest) offset)
    (layout : SweepStaticLayout d) (numeric : SweepNumerics p d.n) (storage : StorageInvariant s)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 41 (by decide))
    (hStart : s.naturals 3=offset) (hOrder : s.naturals 5=node.order)
    (hC : factorMemoryMatrix node.order s.memory (s.naturals 14)=C)
    (hRound :
      let lo := if horizontal then node.cell.lowerY else node.cell.lowerX
      let hi := if horizontal then node.cell.upperY else node.cell.upperX
      realValue (roundBits p.b (realValue (roundBits p.b (lo+hi))/2))=node.cell.midpoint horizontal)
    (probe : localRankValue p.b p.newtonCount p.magnitude horizontal (node.cell.midpoint horizontal) C=some r)
    (hzero : r≠0) (hfull : r≠node.order) (hFit : s.naturals 7+node.order*r ≤ p.entryCap) :
    ∃T,T ≤ p.newtonCount*(16384*(node.order+1)^3)+91*node.order*node.order+22*node.order+239 ∧
      let t := runFrom actualLevelProgram A tape s T
      t.pc=(numericalEmbedding actualLocalSplitKernel).labels 3219 ∧ t.status=.running ∧
      t.precision=some p.b ∧ t.usedBits=s.usedBits ∧
      t.naturals 192=node.order ∧ t.naturals 193=d.compact ∧ t.naturals 196=r ∧
      t.naturals 207=(if horizontal then 1 else 0) ∧ realValue (t.reals 160)=node.cell.midpoint horizontal ∧
      t.naturals 82=node.order ∧ t.naturals 83=r ∧
      t.naturals 80=s.naturals 7+node.order*r ∧ t.naturals 80 ≤ t.naturals 73 ∧
      factorMemoryMatrix node.order t.memory d.compact=C := by
  obtain ⟨hPos,hEnd⟩ := SweepMemory.next_positive s.memory d.buffers S Q old frames node rest offset rep
  have hmn : node.order ≤ d.n := by omega
  obtain ⟨hsmall,hdecode⟩ := SweepNumerics.block p d.n node.order numeric hmn
  have hsq := Nat.mul_le_mul hmn hmn
  have hCell : storedCell s.memory (s.naturals 13) (s.naturals 3)=node.cell := by
    rw [ctx.cells,hStart]
    have he := storedCells_parent s.memory d.cells 0 (frames.flatMap FrameData.children) rest node rep.partition.cells
    have hp := SweepMemory.child_prefix_order s.memory d.buffers S Q old frames (node::rest) offset rep
    simpa only [Nat.zero_add,hp] using he
  have hCut := cells_midpoint_exact actualLocalSplitKernel s p.b horizontal node.cell hCell hRound
  have hMagnitude : realValue (s.reals 10)=p.magnitude^100/4 := by
    simpa only [ctx.magnitude] using ctx.upper
  have hScratch : s.naturals 14+2*node.order*node.order ≤ s.naturals 26 := by
    rw [ctx.compact,ctx.scratch]
    have hh:=layout.compact_scratch
    nlinarith
  have hWork : s.naturals 14+2*node.order*node.order ≤ s.naturals 16 := by
    rw [ctx.compact,ctx.workspace]
    have hh:=layout.compact_work
    nlinarith
  obtain ⟨T,hT,tpc,ts,tp,tbits,tm,ti,tr,th,tc,trows,tcols,tend,tfit,tC⟩ :=
    prepared_request_prefix_of_order A tape s node.order hOrder p.b p.magnitude
      (node.cell.midpoint horizontal) horizontal r C numeric.precision (by omega) hsmall hdecode
      hpc ctx.status ctx.precision storage ctx.horizontal ctx.realTwo ctx.zero ctx.one ctx.two
      hMagnitude (by simpa only [ctx.terms] using ctx.logTwo)
      (by simpa only [ctx.terms] using ctx.pi) hCut hC hScratch hWork
      (by simpa only [ctx.count] using probe) hzero hfull
      (by simpa only [ctx.entryCap] using hFit)
  refine ⟨T,?_,tpc,ts,tp,tbits,tm,?_,tr,th,tc,trows,tcols,tend,tfit,?_⟩
  · simpa only [ctx.count] using hT
  · exact ti.trans ctx.compact
  · rw [← ctx.compact]
    exact tC

end SchurFormal.BFSLevelVM
