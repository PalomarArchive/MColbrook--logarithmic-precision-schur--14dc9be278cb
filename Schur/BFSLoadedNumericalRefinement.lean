module
public import Schur.BFSPreparedNumericalOrder
public import Schur.BFSSweepControlFrame
public import Schur.BFSSweepLayout
public import Schur.BFSSweepNumerics
public import Schur.BFSLevelLoadedMidpoint
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical QRFactorVM CellStorage
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters
local instance : NeZero actualLevelProgram.realRegisters := ⟨by change (224:ℕ)≠0;decide⟩

@[expose] def numericalParentWork (p : Controls) (m : ℕ) : ℕ :=
  (p.newtonCount+2)*32768*(m+1)^3+1024*(m+1)^2*(p.wordWidth+p.seriesCount+1)

/-- The real numerical child preserves all live sweep data. Its mathematical
cut is derived from the stored cell and the exact dyadic midpoint calculation. -/
theorem loaded_numerical_refines {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (S Q : Matrix (Fin d.n) (Fin d.n) ℂ) (old : List BlockNode)
    (frames : List FrameData) (node : BlockNode) (rest : List BlockNode) (offset : ℕ)
    (C : Matrix (Fin node.order) (Fin node.order) ℂ) (out : LocalSplitResult node.order)
    (ctx : SweepContext actualLocalSplitKernel s p d horizontal)
    (rep : SweepMemory s.memory d.buffers S Q old frames (node::rest) offset)
    (layout : SweepStaticLayout d) (numeric : SweepNumerics p d.n)
    (storage : StorageInvariant s)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 41 (by decide))
    (hStart : s.naturals 3=offset) (hOrder : s.naturals 5=node.order)
    (hC : factorMemoryMatrix node.order s.memory (s.naturals 14)=C)
    (hused : s.naturals 7 ≤ p.entryCap)
    (hcap : ∀ r, r ≤ node.order → s.naturals 7+node.order*r ≤ p.entryCap →
      s.usedBits+2*p.wordWidth*(node.order*r) ≤ cap)
    (hRound :
      let lo := if horizontal then node.cell.lowerY else node.cell.lowerX
      let hi := if horizontal then node.cell.upperY else node.cell.upperX
      realValue (roundBits p.b (realValue (roundBits p.b (lo+hi))/2))=node.cell.midpoint horizontal)
    (hvalue : localSplitValue tape p.b p.newtonCount p.seriesCount p.ell p.wordWidth p.entryCap
      p.magnitude horizontal (node.cell.midpoint horizontal) C s.usedBits (s.naturals 7)=some out) :
    ∃ T, T ≤ numericalParentWork p node.order+39 ∧
      let t := runFrom actualLevelProgram A tape s T
      t.pc=controlLabel actualLocalSplitKernel 74 (by decide) ∧ t.status=.running ∧
      SweepContext actualLocalSplitKernel t p d horizontal ∧
      SweepMemory t.memory d.buffers S Q old frames (node::rest) offset ∧
      t.naturals 3=offset ∧ t.naturals 4=s.naturals 4 ∧ t.naturals 5=node.order ∧
      t.naturals 7=s.naturals 7 ∧ t.naturals 8=s.naturals 8 ∧
      t.usedBits=out.nextBit ∧ t.naturals 196=out.rank.val ∧
      t.naturals 197=(if out.rank.val=0 ∨ out.rank.val=node.order then 1 else 0) ∧
      t.naturals 198=0 ∧ t.naturals 199=out.nextEntry ∧
      (if out.rank.val=0 ∨ out.rank.val=node.order then out.basis=1
        else MultiplyVM.memoryMatrix node.order d.localBasis t.memory=out.basis) ∧
      realValue (t.reals 5)=node.cell.midpoint horizontal ∧ StorageInvariant t ∧
      SweepControlFrame actualLocalSplitKernel s t := by
  obtain ⟨hPos,hEnd⟩ := SweepMemory.next_positive s.memory d.buffers S Q old frames node rest offset rep
  have hmn : node.order ≤ d.n := by omega
  obtain ⟨hsmall,hdecode⟩ := SweepNumerics.block p d.n node.order numeric hmn
  have hsq := Nat.mul_le_mul hmn hmn
  have hCell : storedCell s.memory (s.naturals 13) (s.naturals 3)=node.cell := by
    rw [ctx.cells,hStart]
    have he := storedCells_parent s.memory d.cells 0 (frames.flatMap FrameData.children)
      rest node rep.partition.cells
    have hp := SweepMemory.child_prefix_order s.memory d.buffers S Q old frames (node::rest) offset rep
    simpa only [Nat.zero_add,hp] using he
  have hCut := cells_midpoint_exact actualLocalSplitKernel s p.b horizontal node.cell hCell hRound
  have hMagnitude : realValue (s.reals 10)=p.magnitude^100/4 := by
    simpa only [ctx.magnitude] using ctx.upper
  have hScratch : s.naturals 26<s.naturals 14 ∨ s.naturals 14+2*node.order*node.order ≤ s.naturals 26 := by
    right
    rw [ctx.scratch,ctx.compact]
    have hh := layout.compact_scratch
    nlinarith
  have hInputWork : s.naturals 14+2*node.order*node.order ≤ s.naturals 16 := by
    rw [ctx.compact,ctx.workspace]
    have hh := layout.compact_work
    nlinarith
  have hBasisWork : s.naturals 15+2*node.order*node.order ≤ s.naturals 16 := by
    rw [ctx.localBasis,ctx.workspace]
    have hh := layout.basis_work
    nlinarith
  obtain ⟨T,hT,tpc,ts,tp,tb,tr,ti,tf,te,tbasis,tstore,tcut,tn,trf,counters,toutside⟩ :=
    prepared_numerical_some_of_order A tape s p.b p.magnitude (node.cell.midpoint horizontal)
      horizontal node.order hOrder C out numeric.precision (by omega) hsmall hdecode
      (by simpa only [ctx.ell] using numeric.endpoint)
      (by simpa only [ctx.ell,ctx.width] using numeric.uniform)
      (by simpa only [ctx.width] using numeric.word)
      (by simpa only [ctx.terms] using numeric.series)
      (by simpa only [ctx.terms] using numeric.scaled)
      hpc ctx.status ctx.precision storage ctx.horizontal ctx.realTwo ctx.zero ctx.one ctx.two
      hMagnitude (by simpa only [ctx.terms] using ctx.logTwo)
      (by simpa only [ctx.terms] using ctx.pi) hCut hC hScratch hInputWork hBasisWork
      (by simpa only [ctx.entryCap] using hused)
      (by simpa only [ctx.entryCap,ctx.width] using hcap)
      (by simpa only [ctx.count,ctx.terms,ctx.ell,ctx.width,ctx.entryCap] using hvalue)
  let t := runFrom actualLevelProgram A tape s T
  have control : SweepControlFrame actualLocalSplitKernel s t := by
    apply sweep_control_frame_of_bounds actualLocalSplitKernel s t ts (tp.trans ctx.precision.symm)
    · intro r hr h64 _ _ _ _
      exact tn r hr h64
    · exact trf
  have nextContext := SweepContext.control_frame actualLocalSplitKernel s t p d horizontal ctx control
  have nextRep : SweepMemory t.memory d.buffers S Q old frames (node::rest) offset := by
    apply kernel_sweep_memory_frame s.memory t.memory d.buffers S Q old frames (node::rest)
      offset node.order d.compact d.localBasis d.workspace d.scratch rep layout.kernel hmn
    simpa only [ctx.localBasis,ctx.workspace,ctx.scratch] using toutside
  have stable (j : ℕ) (hj : j<32) :
      t.naturals ⟨j,by change j<256;omega⟩=s.naturals ⟨j,by change j<256;omega⟩ :=
    tn _ (Or.inl hj) (by change j<64;omega)
  have h3 : t.naturals 3=offset := (stable 3 (by decide)).trans hStart
  have h4 : t.naturals 4=s.naturals 4 := stable 4 (by decide)
  have h5 : t.naturals 5=node.order := (stable 5 (by decide)).trans hOrder
  have h7 : t.naturals 7=s.naturals 7 := stable 7 (by decide)
  have h8 : t.naturals 8=s.naturals 8 := stable 8 (by decide)
  refine ⟨T,?_,tpc,ts,nextContext,nextRep,h3,h4,h5,h7,h8,tb,tr,ti,tf,te,?_,tcut,tstore,control⟩
  · simpa only [numericalParentWork,ctx.count,ctx.width,ctx.terms] using hT
  · by_cases htrivial : out.rank.val=0 ∨ out.rank.val=node.order
    · simpa only [if_pos htrivial] using tbasis
    · have hBasis : factorMemoryMatrix node.order t.memory (s.naturals 15)=out.basis := by
        simpa only [if_neg htrivial] using tbasis
      change MultiplyVM.memoryMatrix node.order (s.naturals 15) t.memory=out.basis at hBasis
      simpa only [if_neg htrivial,ctx.localBasis] using hBasis

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
