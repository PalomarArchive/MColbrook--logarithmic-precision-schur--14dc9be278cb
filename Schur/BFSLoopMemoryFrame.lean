module
public import Schur.BFSLoopLayout
public section
namespace SchurFormal.BFSPhysical
open SchurFormal.Operational SubdivisionValue MultiplyVM
set_option backward.isDefEq.respectTransparency false

/-- Numerical scratch and compact block buffers lie outside every live sweep
buffer. Their actual byte frame therefore transports the whole invariant. -/
theorem SweepMemory.memory_frame {n : ℕ} (before after : ℕ → BinaryFloat)
    (ptr : SweepBuffers) (S Q : Matrix (Fin n) (Fin n) ℂ) (old : List BlockNode)
    (frames : List FrameData) (rest : List BlockNode) (offset : ℕ)
    (h : SweepMemory before ptr S Q old frames rest offset)
    (same : ∀ i a, InSweepBuffer ptr n i a → after a=before a) :
    SweepMemory after ptr S Q old frames rest offset := by
  refine ⟨h.old_positive,h.old_sum,h.old_decomposition,h.placement,h.children,h.offset_sum,
    ?_,?_,?_,?_,?_⟩
  · apply physicalPartition_memory_frame before after n ptr.markers ptr.cells _ h.partition
    intro a ha
    rcases ha with ha | ha
    · exact same .cells a ha
    · apply same .markers a
      change ptr.markers ≤ a ∧ a<ptr.markers+(n+1)
      omega
  · intro i hi
    rw [same .snapshot (ptr.snapshot+i) (by
      change ptr.snapshot ≤ ptr.snapshot+i ∧ ptr.snapshot+i<ptr.snapshot+(n+1)
      omega)]
    exact h.snapshot i hi
  · refine (memoryMatrix_interval_frame before after ptr.schur ?_).trans h.schur
    intro a hlo hhi
    exact same .schur a ⟨hlo,hhi⟩
  · refine (memoryMatrix_interval_frame before after ptr.basis ?_).trans h.basis
    intro a hlo hhi
    exact same .basis a ⟨hlo,hhi⟩
  · refine (memoryMatrix_interval_frame before after ptr.frame ?_).trans h.frame
    intro a hlo hhi
    exact same .frame a ⟨hlo,hhi⟩

end SchurFormal.BFSPhysical
