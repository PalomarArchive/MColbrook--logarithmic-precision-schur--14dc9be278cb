module
public import Schur.BFSPhysicalFrame
public import Schur.BFSScalarFrameAppend
public import Schur.IncrementalFrameAssembly
public section
namespace SchurFormal.BFSPhysical
open SchurFormal.Operational SubdivisionValue MultiplyVM
set_option backward.isDefEq.respectTransparency false

/-- Fixed physical buffers used throughout the old-parent sweep. The current
partition and its immutable old snapshot have distinct roles. -/
structure SweepBuffers where
  schur : ℕ
  basis : ℕ
  frame : ℕ
  markers : ℕ
  snapshot : ℕ
  cells : ℕ

@[expose] def ValidFrameChildren (f : FrameData) : Prop :=
  PositiveNodes f.children ∧ (f.children.map BlockNode.order).sum=f.oldNode.order

/-- The matrix S is unchanged until every old parent has been processed.
Only the physical cell partition and the diagonal basis frame grow here. -/
structure SweepMemory {n : ℕ} (memory : ℕ → BinaryFloat) (ptr : SweepBuffers)
    (S Q : Matrix (Fin n) (Fin n) ℂ) (old : List BlockNode)
    (frames : List FrameData) (rest : List BlockNode) (offset : ℕ) : Prop where
  old_positive : PositiveNodes old
  old_sum : (old.map BlockNode.order).sum=n
  old_decomposition : old=frames.map FrameData.oldNode++rest
  placement : Placed 0 frames
  children : ∀ f ∈ frames, ValidFrameChildren f
  offset_sum : offset=(frames.map (fun f => f.oldNode.order)).sum
  partition : PhysicalPartition memory n ptr.markers ptr.cells
    (frames.flatMap FrameData.children++rest)
  snapshot : ∀ i, i ≤ n →
    (realValue (memory (ptr.snapshot+i))=0 ↔ partitionMarker old n i=false)
  schur : memoryMatrix n ptr.schur memory=S
  basis : memoryMatrix n ptr.basis memory=Q
  frame : memoryMatrix n ptr.frame memory=assembleFrames n frames

theorem SweepMemory.current_order {n : ℕ} (memory : ℕ → BinaryFloat)
    (ptr : SweepBuffers) (S Q : Matrix (Fin n) (Fin n) ℂ) (old : List BlockNode)
    (frames : List FrameData) (rest : List BlockNode) (offset : ℕ)
    (h : SweepMemory memory ptr S Q old frames rest offset) :
    offset+(rest.map BlockNode.order).sum=n := by
  have he := h.old_sum
  rw [h.old_decomposition,List.map_append,List.sum_append,List.map_map] at he
  simpa only [Function.comp_def,← h.offset_sum] using he

theorem SweepMemory.next_positive {n : ℕ} (memory : ℕ → BinaryFloat)
    (ptr : SweepBuffers) (S Q : Matrix (Fin n) (Fin n) ℂ) (old : List BlockNode)
    (frames : List FrameData) (node : BlockNode) (rest : List BlockNode) (offset : ℕ)
    (h : SweepMemory memory ptr S Q old frames (node::rest) offset) :
    0<node.order ∧ offset+node.order ≤ n := by
  have hp := h.old_positive node (by rw [h.old_decomposition]; simp)
  have he := SweepMemory.current_order memory ptr S Q old frames (node::rest) offset h
  simp only [List.map_cons,List.sum_cons] at he
  exact ⟨hp,by omega⟩

theorem SweepMemory.frames_before {n : ℕ} (memory : ℕ → BinaryFloat)
    (ptr : SweepBuffers) (S Q : Matrix (Fin n) (Fin n) ℂ) (old : List BlockNode)
    (frames : List FrameData) (rest : List BlockNode) (offset : ℕ)
    (h : SweepMemory memory ptr S Q old frames rest offset) :
    ∀ f ∈ frames, f.start+f.oldNode.order ≤ offset := by
  have hp := Placed_end_le h.placement
  simpa only [Nat.zero_add,← h.offset_sum] using hp

end SchurFormal.BFSPhysical
