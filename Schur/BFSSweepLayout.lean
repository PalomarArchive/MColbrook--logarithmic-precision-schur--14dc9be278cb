module
public import Schur.BFSSweepContext
public import Schur.BFSKernelMemoryFrame
public import Schur.CopyIntervals
public import Schur.BlockExtractStorage
public import Schur.FrameStorage
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational BFSPhysical CopyVM
set_option backward.isDefEq.respectTransparency false

structure SweepStaticLayout (d : SweepData) : Prop where
  sweep : SweepLayout d.buffers d.n
  kernel : SweepKernelLayout d.buffers d.n d.compact d.localBasis d.workspace d.scratch
  source_compact : d.schur+2*d.n*d.n ≤ d.compact
  frame_basis : d.frame+2*d.n*d.n ≤ d.localBasis
  compact_work : d.compact+2*d.n*d.n ≤ d.workspace
  basis_work : d.localBasis+2*d.n*d.n ≤ d.workspace
  compact_scratch : d.compact+2*d.n*d.n ≤ d.scratch

theorem SweepStaticLayout.extract_separated (d : SweepData) (h : SweepStaticLayout d)
    (m offset : ℕ) (hbound : offset+m ≤ d.n) :
    Separated (FrameStorage.blockExtractConfig d.n m d.schur d.compact offset) := by
  apply separated_of_disjoint_intervals
    (FrameStorage.blockExtractConfig d.n m d.schur d.compact offset)
    (by exact hbound) (by change 0+m ≤ m;omega)
  left
  change d.schur+2*d.n*(offset+m) ≤ d.compact
  have hh := Nat.mul_le_mul_left (2*d.n) hbound
  have hs := h.source_compact
  nlinarith

theorem SweepStaticLayout.frame_separated (d : SweepData) (h : SweepStaticLayout d)
    (m offset : ℕ) (hbound : offset+m ≤ d.n) :
    Separated (FrameStorage.frameCopyConfig d.n m d.localBasis d.frame offset) := by
  apply separated_of_disjoint_intervals
    (FrameStorage.frameCopyConfig d.n m d.localBasis d.frame offset)
    (by change 0+m ≤ m;omega) (by exact hbound)
  right
  change d.frame+2*d.n*(offset+m) ≤ d.localBasis
  have hh := Nat.mul_le_mul_left (2*d.n) hbound
  have hs := h.frame_basis
  nlinarith

end SchurFormal.BFSLevelVM
