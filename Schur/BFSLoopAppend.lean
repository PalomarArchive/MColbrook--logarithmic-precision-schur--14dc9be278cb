module
public import Schur.BFSLoopInvariant
public import Schur.BFSProcessHead
public section
namespace SchurFormal.BFSPhysical
open SchurFormal.Operational SubdivisionValue MultiplyVM
set_option backward.isDefEq.respectTransparency false

/-- Completing one concrete parent visit extends the invariant in source order.
Its physical and numerical fields are supplied by the actual head simulation. -/
theorem SweepMemory.append {n : ℕ} (before after : ℕ → BinaryFloat)
    (ptr : SweepBuffers) (S Q : Matrix (Fin n) (Fin n) ℂ) (old : List BlockNode)
    (frames : List FrameData) (node : BlockNode) (rest : List BlockNode) (offset : ℕ)
    (frame : FrameData) (h : SweepMemory before ptr S Q old frames (node::rest) offset)
    (hOld : frame.oldNode=node) (hStart : frame.start=offset)
    (hChildren : ValidFrameChildren frame)
    (hPartition : PhysicalPartition after n ptr.markers ptr.cells
      (frames.flatMap FrameData.children++frame.children++rest))
    (hSnapshot : ∀ i, i ≤ n → after (ptr.snapshot+i)=before (ptr.snapshot+i))
    (hS : memoryMatrix n ptr.schur after=S) (hQ : memoryMatrix n ptr.basis after=Q)
    (hFrame : memoryMatrix n ptr.frame after=assembleFrames n (frames++[frame])) :
    SweepMemory after ptr S Q old (frames++[frame]) rest (offset+node.order) := by
  constructor
  · exact h.old_positive
  · exact h.old_sum
  · simpa only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.singleton_append,hOld] using h.old_decomposition
  · apply Placed_snoc h.placement frame
    simpa only [Nat.zero_add,← h.offset_sum] using hStart
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact h.children f hf
    · exact (List.mem_singleton.mp hf) ▸ hChildren
  · simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Nat.add_zero,hOld]
    rw [h.offset_sum]
  · simpa only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.append_assoc] using hPartition
  · intro i hi
    rw [hSnapshot i hi]
    exact h.snapshot i hi
  · exact hS
  · exact hQ
  · exact hFrame

theorem processHead_valid_children {cap n : ℕ} (tape : FairBitTape cap)
    (p : Controls) (horizontal : Bool) (S : Matrix (Fin n) (Fin n) ℂ)
    (node : BlockNode) (offset start used : ℕ) (result : FrameData×ℕ×ℕ)
    (hpos : 0<node.order)
    (h : processHead tape p horizontal S node offset start used=some result) :
    ValidFrameChildren result.1 := by
  have h0 : node.order≠0 := by omega
  by_cases h1 : node.order=1
  · have he : result=(⟨offset,node,1,[node]⟩,start,used) := by
      simpa [processHead,h0,h1] using h.symm
    subst result
    constructor
    · intro child hc
      have he : child=node := List.mem_singleton.mp hc
      simpa only [he] using hpos
    · simp
  cases hC : extractBlockValue S offset node.order with
  | none => simp [processHead,h0,h1,hC] at h
  | some C =>
    cases hLocal : localSplitValue tape p.b p.newtonCount p.seriesCount p.ell p.wordWidth
        p.entryCap p.magnitude horizontal (node.cell.midpoint horizontal) C start used with
    | none => simp [processHead,h0,h1,hC,hLocal] at h
    | some localResult =>
      have he : result=(⟨offset,node,localResult.basis,splitChildren node horizontal localResult.rank⟩,
          localResult.nextBit,localResult.nextEntry) := by
        simpa [processHead,h0,h1,hC,hLocal] using h.symm
      subst result
      refine ⟨?_,splitChildren_sum node horizontal localResult.rank⟩
      exact (positiveNodes_iff_map _).mpr (splitChildren_positive node horizontal localResult.rank hpos)

end SchurFormal.BFSPhysical
