module
public import Schur.BFSSourceSweep
public import Schur.SubdivisionPrefixes
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem source_sweep_head_invariant {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s₀ s : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (S Q : Matrix (Fin d.n) (Fin d.n) ℂ) (old : List BlockNode) (gridBits : ℕ)
    (frames : List FrameData) (node : BlockNode) (rest : List BlockNode) (offset bits used : ℕ)
    (head : FrameData×ℕ×ℕ) (layout : SweepStaticLayout d) (numeric : SweepNumerics p d.n)
    (hRoom : 2*p.wordWidth*p.entryCap+gridBits ≤ cap)
    (hRound : node.order≠1 →
      let lo := if horizontal then node.cell.lowerY else node.cell.lowerX
      let hi := if horizontal then node.cell.upperY else node.cell.upperX
      realValue (roundBits p.b (realValue (roundBits p.b (lo+hi))/2))=node.cell.midpoint horizontal)
    (inv : SourceSweepInvariant (cap:=cap) (inputOrder:=inputOrder) s₀ s p d horizontal
      S Q old gridBits frames (node::rest) offset bits used)
    (hHead : processHead tape p horizontal S node offset bits used=some head) :
    ∃T,T ≤ parentSweepWork p node.order ∧
      SourceSweepInvariant (cap:=cap) (inputOrder:=inputOrder) s₀
        (runFrom actualLevelProgram A tape s T) p d horizontal S Q old gridBits
        (frames++[head.1]) rest (offset+node.order) head.2.1 head.2.2 := by
  have actualHead : processHead tape p horizontal S node offset s.usedBits (s.naturals 7)=some head := by
    rw [inv.bit_position,inv.entries];exact hHead
  have reservedFit : ∀r,r ≤ node.order → s.naturals 7+node.order*r ≤ p.entryCap →
      s.usedBits+2*p.wordWidth*(node.order*r) ≤ cap := by
    intro r _ hreserve
    exact reserved_packet_bit_fit s.usedBits (s.naturals 7) p.entryCap gridBits p.wordWidth
      node.order r cap (by rw [inv.bit_position,inv.entries];exact inv.bit_ledger) hreserve hRoom
  obtain ⟨T,hT,fpc,fs,fb,fstart,fe,fc,fctx,frep,fstore,fcontrol⟩ :=
    sweep_head_refines A tape s p d horizontal S Q old frames node rest offset head inv.context inv.memory
      layout numeric inv.storage inv.pc inv.start (by rw [inv.entries];exact inv.entry_cap)
      reservedFit hRound actualHead
  obtain ⟨nextLedger,nextCap⟩ := processHead_some_bit_entry_relation tape p horizontal S node offset
    bits used gridBits head inv.entry_cap inv.bit_ledger hHead
  have newCount : (runFrom actualLevelProgram A tape s T).naturals 8=
      ((frames++[head.1]).flatMap FrameData.children++rest).length := by
    rw [fc,inv.count]
    simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      List.length_append,List.length_cons]
    omega
  exact ⟨T,hT,⟨fctx,frep,fstore,fpc,fstart,fe,fb,newCount,nextCap,nextLedger,
    SweepControlFrame.trans actualLocalSplitKernel s₀ s _ inv.controls fcontrol⟩⟩

/-- Every source block prefix is an actual finite execution prefix. This is
available before the next rank probe or packet succeeds. -/
theorem source_block_prefix_execution {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (S Q : Matrix (Fin d.n) (Fin d.n) ℂ) (old : List BlockNode) (gridBits initialBits initialEntries : ℕ)
    (layout : SweepStaticLayout d) (numeric : SweepNumerics p d.n)
    (hRoom : 2*p.wordWidth*p.entryCap+gridBits ≤ cap)
    (hRound : ∀node ∈ old,node.order≠1 →
      let lo := if horizontal then node.cell.lowerY else node.cell.lowerX
      let hi := if horizontal then node.cell.upperY else node.cell.upperX
      realValue (roundBits p.b (realValue (roundBits p.b (lo+hi))/2))=node.cell.midpoint horizontal)
    (hInitial : SourceSweepInvariant (cap:=cap) (inputOrder:=inputOrder) s s p d horizontal
      S Q old gridBits [] old 0 initialBits initialEntries)
    (before : List BlockNode) (frames : List FrameData) (rest : List BlockNode) (bits entries : ℕ)
    (hPrefix : BlockPrefix tape p horizontal S old initialBits initialEntries before frames rest bits entries) :
    ∃T,T ≤ (before.map (fun node => parentSweepWork p node.order)).sum ∧
      SourceSweepInvariant (cap:=cap) (inputOrder:=inputOrder) s
        (runFrom actualLevelProgram A tape s T) p d horizontal S Q old gridBits
        frames rest (before.map BlockNode.order).sum bits entries := by
  induction hPrefix with
  | initial => exact ⟨0,le_rfl,hInitial⟩
  | @scalar before frames node rest bits entries previous hs ih =>
    obtain ⟨T,hT,inv⟩ := ih
    have head : processHead tape p horizontal S node (before.map BlockNode.order).sum bits entries=
        some (⟨(before.map BlockNode.order).sum,node,1,[node]⟩,bits,entries) := by
      simp [processHead,hs]
    have mem : node ∈ old := by rw [BlockPrefix_old_decomposition previous];simp
    obtain ⟨U,hU,next⟩ := source_sweep_head_invariant A tape s _ p d horizontal S Q old gridBits
      frames node rest _ bits entries _ layout numeric hRoom (hRound node mem) inv head
    refine ⟨T+U,?_,?_⟩
    · simpa only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,
        Nat.add_zero] using Nat.add_le_add hT hU
    · rw [Operational.runFrom_add]
      simpa only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,
        Nat.add_zero] using next
  | @split before frames node rest bits entries previous hl C hC out hLocal ih =>
    obtain ⟨T,hT,inv⟩ := ih
    have head : processHead tape p horizontal S node (before.map BlockNode.order).sum bits entries=
        some (⟨(before.map BlockNode.order).sum,node,out.basis,splitChildren node horizontal out.rank⟩,
          out.nextBit,out.nextEntry) := by
      simp [processHead,show node.order≠0 by omega,show node.order≠1 by omega,hC,hLocal]
    have mem : node ∈ old := by rw [BlockPrefix_old_decomposition previous];simp
    obtain ⟨U,hU,next⟩ := source_sweep_head_invariant A tape s _ p d horizontal S Q old gridBits
      frames node rest _ bits entries _ layout numeric hRoom (hRound node mem) inv head
    refine ⟨T+U,?_,?_⟩
    · simpa only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,
        Nat.add_zero] using Nat.add_le_add hT hU
    · rw [Operational.runFrom_add]
      simpa only [List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,
        Nat.add_zero] using next

end SchurFormal.BFSLevelVM
