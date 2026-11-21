module
public import Schur.BFSSweepLayout
public import Schur.BFSMarkerPartition
public section
namespace SchurFormal.BFSPhysical
open Operational SubdivisionValue
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem SweepKernelLayout.kernel_protected {n m : ℕ}
    (before after : ℕ→BinaryFloat) (ptr : SweepBuffers) (compact basis work scratch : ℕ)
    (layout : SweepKernelLayout ptr n compact basis work scratch) (hmn : m≤n)
    (same : ∀a,(a<basis ∨basis+2*m*m≤a) →
      (a<work ∨LocalSplitWorkspace.envelope work m≤a) → a≠scratch →after a=before a) :
    ∀i a,InSweepBuffer ptr n i a→after a=before a := by
  intro i a ha
  apply same a
  · have interval:=layout.basis i a ha
    have square:=Nat.mul_le_mul hmn hmn
    rcases interval with left|right
    · exact Or.inl left
    · right;nlinarith
  · rcases layout.work i a ha with left|right
    · exact Or.inl left
    · exact Or.inr ((workspace_envelope_mono work m n hmn).trans right)
  · exact layout.scratch i a ha

theorem SweepKernelLayout.compact_protected {n m : ℕ}
    (before after : ℕ→BinaryFloat) (ptr : SweepBuffers) (compact basis work scratch : ℕ)
    (layout : SweepKernelLayout ptr n compact basis work scratch) (hmn : m≤n)
    (same : ∀a,a<compact ∨compact+2*m*m≤a→after a=before a) :
    ∀i a,InSweepBuffer ptr n i a→after a=before a := by
  intro i a ha
  apply same a
  have interval:=layout.compact i a ha
  have square:=Nat.mul_le_mul hmn hmn
  rcases interval with left|right
  · exact Or.inl left
  · right;nlinarith

theorem marker_partition_of_live_memory {n : ℕ}
    (before after : ℕ→BinaryFloat) (ptr : SweepBuffers) (nodes : List BlockNode)
    (rep : MarkerPartition before n ptr.markers nodes)
    (same : ∀i a,InSweepBuffer ptr n i a→after a=before a) :
    MarkerPartition after n ptr.markers nodes := by
  apply MarkerPartition.memory_frame before after n ptr.markers nodes rep
  intro j hj
  exact same .markers _ (by
    change ptr.markers≤ptr.markers+j ∧ptr.markers+j<ptr.markers+(n+1)
    omega)

#print axioms SweepKernelLayout.kernel_protected
#print axioms SweepKernelLayout.compact_protected
#print axioms marker_partition_of_live_memory
end SchurFormal.BFSPhysical
