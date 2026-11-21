module
public import Schur.BFSLevelScalarParent
public import Schur.BFSScalarSweep
public import Schur.BFSProcessHead
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical MultiplyVM
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- Full scalar source-head refinement with the literal physical partition,
immutable snapshot and incrementally assembled basis frame. -/
theorem scalar_parent_refines {inputOrder cap n : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : FairBitTape cap) (s : MachineState (levelProgram k))
    (ptr : SweepBuffers) (S Q : Matrix (Fin n) (Fin n) ℂ) (old : List BlockNode)
    (frames : List FrameData) (node : BlockNode) (rest : List BlockNode) (offset : ℕ)
    (p : Controls) (horizontal : Bool)
    (rep : SweepMemory s.memory ptr S Q old frames (node::rest) offset)
    (horder : node.order=1) (hpc : s.pc=controlLabel k 12 (by decide))
    (hs : s.status=.running) (hn : s.naturals 0=n) (hm : s.naturals 12=ptr.snapshot)
    (hstart : s.naturals 3=offset) (hFrame : s.naturals 10=ptr.frame)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (hzero : realValue (s.reals 8)=0) (hone : realValue (s.reals 9)=1)
    (hSafe : ScalarStoreSafe ptr n (address ptr.frame n offset offset)) :
    ∃ T, T ≤ 25 ∧
      let f := runFrom (levelProgram k) A tape s T
      let frame : FrameData := ⟨offset,node,1,[node]⟩
      processHead tape p horizontal S node offset s.usedBits (s.naturals 7)=
        some (frame,s.usedBits,s.naturals 7) ∧
      f.pc=controlLabel k 12 (by decide) ∧ f.status=.running ∧
      f.precision=s.precision ∧ f.usedBits=s.usedBits ∧ f.naturals 3=offset+1 ∧
      SweepMemory f.memory ptr S Q old (frames++[frame]) rest (offset+1) ∧
      (∀ r : Fin ((levelProgram k).extraNaturals+3), (r.val<32 ∨ 43 ≤ r.val) →
        r≠3 → r≠4 → r≠5 → f.naturals r=s.naturals r) ∧
      (∀ r : Fin (levelProgram k).realRegisters, r≠16 → f.reals r=s.reals r) ∧
      CounterFrame k s f := by
  have hOffset : s.naturals 3=((frames.map FrameData.oldNode).map BlockNode.order).sum := by
    simpa only [List.map_map,Function.comp_def] using hstart.trans rep.offset_sum
  obtain ⟨T,hT,hPC,hStatus,hPrecision,hBits,hStart,hMemory,hNat,hReal,hCounters⟩ :=
    scalar_parent_return k A tape s old (frames.map FrameData.oldNode) rest node n ptr.snapshot
      rep.old_decomposition rep.old_positive rep.old_sum horder hpc hs hn hm hOffset
      hz h1 h2 hzero rep.snapshot
  refine ⟨T,hT,?_,hPC,hStatus,hPrecision,hBits,hStart.trans (congrArg (fun a => a+1) hstart),
    ?_,hNat,hReal,hCounters⟩
  · simp [processHead,horder]
  · rw [hMemory,hFrame,hstart]
    exact scalar_sweep_memory s.memory ptr S Q old frames node rest offset rep horder
      (s.reals 9) hone hSafe

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
