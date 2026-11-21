module
public import Schur.BFSLoopMemoryFrame
public import Schur.LocalSplitWorkspace
public section
namespace SchurFormal.BFSPhysical
open SchurFormal.Operational SubdivisionValue
set_option backward.isDefEq.respectTransparency false

/-- Static separation of live sweep data from the compact numerical buffers.
The workspace envelope is independent of the Newton iteration count. -/
structure SweepKernelLayout (ptr : SweepBuffers) (n compact localBasis work scratch : ℕ) : Prop where
  compact : ∀ i a, InSweepBuffer ptr n i a → a<compact ∨ compact+2*n*n ≤ a
  basis : ∀ i a, InSweepBuffer ptr n i a → a<localBasis ∨ localBasis+2*n*n ≤ a
  work : ∀ i a, InSweepBuffer ptr n i a →
    a<work ∨ LocalSplitWorkspace.envelope work n ≤ a
  scratch : ∀ i a, InSweepBuffer ptr n i a → a≠scratch

theorem workspace_envelope_mono (work m n : ℕ) (hmn : m ≤ n) :
    LocalSplitWorkspace.envelope work m ≤ LocalSplitWorkspace.envelope work n := by
  have hsq := Nat.mul_le_mul (Nat.add_le_add_right hmn 1) (Nat.add_le_add_right hmn 1)
  dsimp only [LocalSplitWorkspace.envelope]
  simp only [pow_two]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 128 hsq) work

theorem kernel_sweep_memory_frame {n : ℕ} (before after : ℕ → BinaryFloat)
    (ptr : SweepBuffers) (S Q : Matrix (Fin n) (Fin n) ℂ) (old : List BlockNode)
    (frames : List FrameData) (rest : List BlockNode) (offset m compact localBasis work scratch : ℕ)
    (rep : SweepMemory before ptr S Q old frames rest offset)
    (layout : SweepKernelLayout ptr n compact localBasis work scratch) (hmn : m ≤ n)
    (same : ∀ a, (a<localBasis ∨ localBasis+2*m*m ≤ a) →
      (a<work ∨ LocalSplitWorkspace.envelope work m ≤ a) → a≠scratch → after a=before a) :
    SweepMemory after ptr S Q old frames rest offset := by
  apply SweepMemory.memory_frame before after ptr S Q old frames rest offset rep
  intro i a ha
  have hb := layout.basis i a ha
  have hw := layout.work i a ha
  have hsq := Nat.mul_le_mul hmn hmn
  have hmwork := workspace_envelope_mono work m n hmn
  apply same a
  · rcases hb with hb | hb
    · exact Or.inl hb
    · right
      nlinarith
  · rcases hw with hw | hw
    · exact Or.inl hw
    · exact Or.inr (hmwork.trans hw)
  · exact layout.scratch i a ha

theorem compact_sweep_memory_frame {n : ℕ} (before after : ℕ → BinaryFloat)
    (ptr : SweepBuffers) (S Q : Matrix (Fin n) (Fin n) ℂ) (old : List BlockNode)
    (frames : List FrameData) (rest : List BlockNode) (offset m compact localBasis work scratch : ℕ)
    (rep : SweepMemory before ptr S Q old frames rest offset)
    (layout : SweepKernelLayout ptr n compact localBasis work scratch) (hmn : m ≤ n)
    (same : ∀ a, a<compact ∨ compact+2*m*m ≤ a → after a=before a) :
    SweepMemory after ptr S Q old frames rest offset := by
  apply SweepMemory.memory_frame before after ptr S Q old frames rest offset rep
  intro i a ha
  have hb := layout.compact i a ha
  have hsq := Nat.mul_le_mul hmn hmn
  apply same a
  rcases hb with hb | hb
  · exact Or.inl hb
  · right
    nlinarith

end SchurFormal.BFSPhysical
