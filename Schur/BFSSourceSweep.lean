module
public import Schur.BFSHeadRefinement
public import Schur.BFSHeadCounters
public import Schur.BFSSweepComposition
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

/-- The concrete invariant for the successful old-parent sweep. The prefix bit
ledger supplies packet room for each actual reserved Gaussian rectangle. -/
structure SourceSweepInvariant {cap inputOrder : ℕ}
    (s₀ s : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (S Q : Matrix (Fin d.n) (Fin d.n) ℂ) (old : List BlockNode) (gridBits : ℕ)
    (frames : List FrameData) (rest : List BlockNode) (offset bits used : ℕ) : Prop where
  context : SweepContext actualLocalSplitKernel s p d horizontal
  memory : SweepMemory s.memory d.buffers S Q old frames rest offset
  storage : StorageInvariant s
  pc : s.pc=controlLabel actualLocalSplitKernel 12 (by decide)
  start : s.naturals 3=offset
  entries : s.naturals 7=used
  bit_position : s.usedBits=bits
  count : s.naturals 8=(frames.flatMap FrameData.children++rest).length
  entry_cap : used ≤ p.entryCap
  bit_ledger : bits=2*p.wordWidth*used+gridBits
  controls : SweepControlFrame actualLocalSplitKernel s₀ s

theorem source_sweep_refines {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s₀ s : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (S Q : Matrix (Fin d.n) (Fin d.n) ℂ) (old : List BlockNode) (gridBits : ℕ)
    (frames : List FrameData) (rest : List BlockNode) (offset bits used : ℕ)
    (result : List FrameData×ℕ×ℕ)
    (layout : SweepStaticLayout d) (numeric : SweepNumerics p d.n)
    (hRoom : 2*p.wordWidth*p.entryCap+gridBits ≤ cap)
    (hRound : ∀node ∈ old, node.order≠1 →
      let lo := if horizontal then node.cell.lowerY else node.cell.lowerX
      let hi := if horizontal then node.cell.upperY else node.cell.upperX
      realValue (roundBits p.b (realValue (roundBits p.b (lo+hi))/2))=node.cell.midpoint horizontal)
    (hI : SourceSweepInvariant (cap:=cap) (inputOrder:=inputOrder) s₀ s p d horizontal
      S Q old gridBits frames rest offset bits used)
    (hSome : processBlocks tape p horizontal S rest offset bits used=some result) :
    ∃T,T ≤ (rest.map (fun node => parentSweepWork p node.order)).sum ∧
      SourceSweepInvariant (cap:=cap) (inputOrder:=inputOrder) s₀
        (runFrom actualLevelProgram A tape s T) p d horizontal S Q old gridBits
        (frames++result.1) [] (offset+(rest.map BlockNode.order).sum) result.2.1 result.2.2 := by
  let I := fun frames rest offset bits used s =>
    SourceSweepInvariant (cap:=cap) (inputOrder:=inputOrder) s₀ s p d horizontal S Q old gridBits
      frames rest offset bits used
  apply processBlocks_some_execution A tape p horizontal S (fun node => parentSweepWork p node.order)
    I ?_ rest frames offset bits used s result hI hSome
  intro fs node tail pos bs us u head hu hHead
  have nodeOld : node ∈ old := by
    rw [hu.memory.old_decomposition]
    simp
  have actualHead : processHead tape p horizontal S node pos u.usedBits (u.naturals 7)=some head := by
    rw [hu.bit_position,hu.entries]
    exact hHead
  have reservedFit : ∀r,r ≤ node.order → u.naturals 7+node.order*r ≤ p.entryCap →
      u.usedBits+2*p.wordWidth*(node.order*r) ≤ cap := by
    intro r _ hreserve
    apply reserved_packet_bit_fit u.usedBits (u.naturals 7) p.entryCap gridBits p.wordWidth
      node.order r cap
    · rw [hu.bit_position,hu.entries]
      exact hu.bit_ledger
    · exact hreserve
    · exact hRoom
  obtain ⟨T,hT,fpc,fsRunning,fbits,fstart,fentries,fcount,fctx,frep,fstore,fcontrol⟩ :=
    sweep_head_refines A tape u p d horizontal S Q old fs node tail pos head hu.context hu.memory
      layout numeric hu.storage hu.pc hu.start (by rw [hu.entries];exact hu.entry_cap)
      reservedFit (hRound node nodeOld) actualHead
  obtain ⟨nextLedger,nextCap⟩ := processHead_some_bit_entry_relation tape p horizontal S node pos
    bs us gridBits head hu.entry_cap hu.bit_ledger hHead
  have newCount : (runFrom actualLevelProgram A tape u T).naturals 8=
      ((fs++[head.1]).flatMap FrameData.children++tail).length := by
    rw [fcount,hu.count]
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_append,List.length_cons]
    omega
  refine ⟨T,hT,?_⟩
  exact ⟨fctx,frep,fstore,fpc,fstart,fentries,fbits,newCount,nextCap,nextLedger,
    SweepControlFrame.trans actualLocalSplitKernel s₀ u _ hu.controls fcontrol⟩

end SchurFormal.BFSLevelVM
