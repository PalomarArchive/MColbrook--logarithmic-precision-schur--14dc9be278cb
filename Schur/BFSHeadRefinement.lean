module
public import Schur.BFSNonScalarParentRefinement
public import Schur.BFSScalarHeadRefinement
public import Schur.BFSLevelBoundaryFull
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
local instance : NeZero actualLevelProgram.realRegisters := ⟨by change (224:ℕ)≠0;decide⟩

@[expose] def parentSweepWork (p : Controls) (m : ℕ) : ℕ :=
  numericalParentWork p m+48*m*m+18*m+229

/-- Each successful source parent is simulated by the actual loop, including
the scan of the immutable old partition. -/
theorem sweep_head_refines {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (S Q : Matrix (Fin d.n) (Fin d.n) ℂ) (old : List BlockNode)
    (frames : List FrameData) (node : BlockNode) (rest : List BlockNode) (offset : ℕ)
    (head : FrameData×ℕ×ℕ)
    (ctx : SweepContext actualLocalSplitKernel s p d horizontal)
    (rep : SweepMemory s.memory d.buffers S Q old frames (node::rest) offset)
    (layout : SweepStaticLayout d) (numeric : SweepNumerics p d.n) (storage : StorageInvariant s)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 12 (by decide))
    (hStart : s.naturals 3=offset)
    (hused : s.naturals 7 ≤ p.entryCap)
    (hcap : ∀ r, r ≤ node.order → s.naturals 7+node.order*r ≤ p.entryCap →
      s.usedBits+2*p.wordWidth*(node.order*r) ≤ cap)
    (hRound : node.order≠1 →
      let lo := if horizontal then node.cell.lowerY else node.cell.lowerX
      let hi := if horizontal then node.cell.upperY else node.cell.upperX
      realValue (roundBits p.b (realValue (roundBits p.b (lo+hi))/2))=node.cell.midpoint horizontal)
    (hSome : processHead tape p horizontal S node offset s.usedBits (s.naturals 7)=some head) :
    ∃ T, T ≤ parentSweepWork p node.order ∧
      let f := runFrom actualLevelProgram A tape s T
      f.pc=controlLabel actualLocalSplitKernel 12 (by decide) ∧ f.status=.running ∧
      f.usedBits=head.2.1 ∧ f.naturals 3=offset+node.order ∧ f.naturals 7=head.2.2 ∧
      f.naturals 8=s.naturals 8+head.1.children.length-1 ∧
      SweepContext actualLocalSplitKernel f p d horizontal ∧
      SweepMemory f.memory d.buffers S Q old (frames++[head.1]) rest (offset+node.order) ∧
      StorageInvariant f ∧ SweepControlFrame actualLocalSplitKernel s f := by
  by_cases hScalar : node.order=1
  · obtain ⟨T,hT,ret⟩ := scalar_head_refines A tape s p d horizontal S Q old frames node rest
      offset head ctx rep layout storage hpc hStart hScalar hSome
    exact ⟨T,by dsimp [parentSweepWork];omega,ret⟩
  obtain ⟨hPos,hEnd⟩ := SweepMemory.next_positive s.memory d.buffers S Q old frames node rest offset rep
  have hlt : s.naturals 3<s.naturals 0 := by rw [hStart,ctx.order];omega
  let first := loopTestAfter actualLocalSplitKernel s
  have hFirst := loop_test_steps actualLocalSplitKernel A tape s hpc ctx.status
  change runFrom actualLevelProgram A tape s 1=first at hFirst
  have firstPC : first.pc=controlLabel actualLocalSplitKernel 13 (by decide) := by
    simp only [first,loopTestAfter,if_pos hlt]
  have hparts : old=frames.map FrameData.oldNode++node::rest := rep.old_decomposition
  have hStart' : first.naturals 3=((frames.map FrameData.oldNode).map BlockNode.order).sum := by
    change s.naturals 3=_
    rw [hStart]
    simpa only [List.map_map,Function.comp_def] using rep.offset_sum
  obtain ⟨T₁,hT₁,epc,es,estop,eflag,eMemory,ep,eb,en,er⟩ :=
    level_boundary_parent_full actualLocalSplitKernel A tape first old
      (frames.map FrameData.oldNode) rest node d.n d.snapshot hparts rep.old_positive rep.old_sum
      firstPC ctx.status ctx.order ctx.snapshot hStart' ctx.zero ctx.one ctx.two ctx.realZero rep.snapshot
  let e := runFrom actualLevelProgram A tape first T₁
  change e.pc=controlLabel actualLocalSplitKernel 16 (by decide) at epc
  have eControl : SweepControlFrame actualLocalSplitKernel s e := by
    refine ⟨es,ep,?_,?_⟩
    · intro r hr
      apply en r
      dsimp only [FixedSweepNatural] at hr
      omega
    · intro r hr
      apply er r
      intro heq
      have hv:=congrArg Fin.val heq
      change r.val=16 at hv
      dsimp only [FixedSweepReal] at hr
      omega
  have eContext := SweepContext.control_frame actualLocalSplitKernel s e p d horizontal ctx eControl
  have eMemory' : e.memory=s.memory := eMemory
  have eRep : SweepMemory e.memory d.buffers S Q old frames (node::rest) offset := by
    rw [eMemory']
    exact rep
  have firstStorage : StorageInvariant first := storage
  have eStorage : StorageInvariant e :=
    runFrom_storageInvariant actualLevelProgram A tape first firstStorage T₁
  have eStart : e.naturals 3=offset := (en 3 (Or.inl (by change (3:ℕ)<32;decide))).trans hStart
  have eUsed : e.naturals 7=s.naturals 7 := en 7 (Or.inl (by change (7:ℕ)<32;decide))
  have eCount : e.naturals 8=s.naturals 8 := en 8 (Or.inl (by change (8:ℕ)<32;decide))
  have eStop : e.naturals 40=offset+node.order := by
    change e.naturals 40=((frames.map FrameData.oldNode).map BlockNode.order).sum+node.order at estop
    simpa only [List.map_map,Function.comp_def,← rep.offset_sum] using estop
  have eBits : e.usedBits=s.usedBits := eb
  have eSome : processHead tape p horizontal S node offset e.usedBits (e.naturals 7)=some head := by
    rw [eBits,eUsed];exact hSome
  obtain ⟨T₂,hT₂,fpc,fs,fb,fstart,fused,fcount,fctx,frep,fstorage,fframe⟩ :=
    nonscalar_parent_refines A tape e p d horizontal S Q old frames node rest offset head
      eContext eRep layout numeric eStorage epc eStart eStop eflag hScalar
      (by rw [eUsed];exact hused) (by simpa only [eBits,eUsed] using hcap) (hRound hScalar) eSome
  let f := runFrom actualLevelProgram A tape e T₂
  have execution : runFrom actualLevelProgram A tape s (1+T₁+T₂)=f := by
    rw [Operational.runFrom_add,Operational.runFrom_add,hFirst]
  refine ⟨1+T₁+T₂,?_,?_⟩
  · dsimp only [parentSweepWork]
    omega
  · rw [execution]
    refine ⟨fpc,fs,fb,fstart,fused,?_,fctx,frep,fstorage,?_⟩
    · change f.naturals 8=e.naturals 8+head.1.children.length-1 at fcount
      rw [eCount] at fcount
      exact fcount
    · exact SweepControlFrame.trans actualLocalSplitKernel s e f eControl fframe

end SchurFormal.BFSLevelVM
