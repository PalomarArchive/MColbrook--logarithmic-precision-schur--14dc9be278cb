module
public import Schur.BFSBoundaryLoadedPrefix
public import Schur.BFSLevelBoundaryFull
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical QRFactorVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem sweep_loaded_prefix {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : FairBitTape cap)
    (s : MachineState actualLevelProgram) (p : Controls) (d : SweepData) (horizontal : Bool)
    (S Q : Matrix (Fin d.n) (Fin d.n) ℂ) (old : List BlockNode)
    (frames : List FrameData) (node : BlockNode) (rest : List BlockNode) (offset : ℕ)
    (C : Matrix (Fin node.order) (Fin node.order) ℂ)
    (ctx : SweepContext actualLocalSplitKernel s p d horizontal)
    (rep : SweepMemory s.memory d.buffers S Q old frames (node::rest) offset)
    (layout : SweepStaticLayout d) (storage : StorageInvariant s)
    (hpc : s.pc=controlLabel actualLocalSplitKernel 12 (by decide))
    (hStart : s.naturals 3=offset) (hnonscalar : node.order≠1)
    (hExtract : extractBlockValue S offset node.order=some C) :
    ∃T,T ≤ 20*node.order*node.order+9*node.order+31 ∧
      let e := runFrom actualLevelProgram A tape s T
      e.pc=controlLabel actualLocalSplitKernel 41 (by decide) ∧
      SweepContext actualLocalSplitKernel e p d horizontal ∧
      SweepMemory e.memory d.buffers S Q old frames (node::rest) offset ∧
      e.naturals 3=offset ∧ e.naturals 4=offset+node.order ∧ e.naturals 5=node.order ∧
      factorMemoryMatrix node.order e.memory (e.naturals 14)=C ∧
      e.usedBits=s.usedBits ∧ e.naturals 7=s.naturals 7 ∧ e.naturals 8=s.naturals 8 ∧
      StorageInvariant e ∧ SweepControlFrame actualLocalSplitKernel s e := by
  obtain ⟨hPos,hEnd⟩ := SweepMemory.next_positive s.memory d.buffers S Q old frames node rest offset rep
  have hlt : s.naturals 3<s.naturals 0 := by rw [hStart,ctx.order];omega
  let first := loopTestAfter actualLocalSplitKernel s
  have hFirst := loop_test_steps actualLocalSplitKernel A tape s hpc ctx.status
  change runFrom actualLevelProgram A tape s 1=first at hFirst
  have firstPC : first.pc=controlLabel actualLocalSplitKernel 13 (by decide) := by
    simp only [first,loopTestAfter,if_pos hlt]
  have hStart' : first.naturals 3=((frames.map FrameData.oldNode).map BlockNode.order).sum := by
    change s.naturals 3=_
    rw [hStart]
    simpa only [List.map_map,Function.comp_def] using rep.offset_sum
  obtain ⟨T₁,hT₁,epc,es,estop,eflag,eMemory,ep,eb,en,er⟩ :=
    level_boundary_parent_full actualLocalSplitKernel A tape first old (frames.map FrameData.oldNode)
      rest node d.n d.snapshot rep.old_decomposition rep.old_positive rep.old_sum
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
    rw [eMemory'];exact rep
  have firstStorage : StorageInvariant first := storage
  have eStorage := runFrom_storageInvariant actualLevelProgram A tape first firstStorage T₁
  have eStart : e.naturals 3=offset := (en 3 (Or.inl (by change (3:ℕ)<32;decide))).trans hStart
  have eUsed : e.naturals 7=s.naturals 7 := en 7 (Or.inl (by change (7:ℕ)<32;decide))
  have eCount : e.naturals 8=s.naturals 8 := en 8 (Or.inl (by change (8:ℕ)<32;decide))
  have eStop : e.naturals 40=offset+node.order := by
    change e.naturals 40=((frames.map FrameData.oldNode).map BlockNode.order).sum+node.order at estop
    simpa only [List.map_map,Function.comp_def,← rep.offset_sum] using estop
  have eBits : e.usedBits=s.usedBits := eb
  let T₂ := (20*node.order+4)*node.order+22
  obtain ⟨fpc,fctx,frep,fstart,fstop,forder,fC,fb,fu,fc,fstore,fcontrol⟩ :=
    boundary_loaded_prefix A tape e p d horizontal S Q old frames node rest offset C eContext eRep
      layout eStorage epc eStart eStop eflag hnonscalar hExtract
  let f := runFrom actualLevelProgram A tape e T₂
  have execution : runFrom actualLevelProgram A tape s (1+T₁+T₂)=f := by
    rw [Operational.runFrom_add A tape s (1+T₁) T₂,
      Operational.runFrom_add A tape s 1 T₁,hFirst]
  refine ⟨1+T₁+T₂,?_,?_⟩
  · dsimp only [T₂]
    nlinarith
  · rw [execution]
    exact ⟨fpc,fctx,frep,fstart,fstop,forder,fC,fb.trans eBits,fu.trans eUsed,fc.trans eCount,
      fstore,SweepControlFrame.trans actualLocalSplitKernel s e f eControl fcontrol⟩

end SchurFormal.BFSLevelVM
