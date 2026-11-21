module
public import Schur.BFSFrameCopyMemory
public section
namespace SchurFormal.BFSPhysical
open SchurFormal.Operational SubdivisionValue MultiplyVM
set_option backward.isDefEq.respectTransparency false

inductive SweepBuffer where
  | schur | basis | frame | cells | markers | snapshot
  deriving DecidableEq

@[expose] def sweepBase (ptr : SweepBuffers) : SweepBuffer → ℕ
  | .schur => ptr.schur | .basis => ptr.basis | .frame => ptr.frame
  | .cells => ptr.cells | .markers => ptr.markers | .snapshot => ptr.snapshot

@[expose] def sweepLength (n : ℕ) : SweepBuffer → ℕ
  | .cells => 4*n | .markers | .snapshot => n+1 | _ => 2*n*n

@[expose] def InSweepBuffer (ptr : SweepBuffers) (n : ℕ) (i : SweepBuffer) (a : ℕ) : Prop :=
  sweepBase ptr i ≤ a ∧ a<sweepBase ptr i+sweepLength n i

@[expose] def OutsideSweepBuffer (ptr : SweepBuffers) (n : ℕ) (i : SweepBuffer) (a : ℕ) : Prop :=
  a<sweepBase ptr i ∨ sweepBase ptr i+sweepLength n i ≤ a

/-- Static heap separation, independent of numerical success or random bits. -/
structure SweepLayout (ptr : SweepBuffers) (n : ℕ) : Prop where
  disjoint : ∀ i j, i≠j → sweepBase ptr i+sweepLength n i ≤ sweepBase ptr j ∨
    sweepBase ptr j+sweepLength n j ≤ sweepBase ptr i

theorem SweepLayout.outside {ptr : SweepBuffers} {n : ℕ} (h : SweepLayout ptr n)
    (i j : SweepBuffer) (hne : i≠j) (a : ℕ) (ha : InSweepBuffer ptr n j a) :
    OutsideSweepBuffer ptr n i a := by
  have hs := h.disjoint i j hne
  dsimp only [InSweepBuffer] at ha
  dsimp only [OutsideSweepBuffer]
  omega

theorem memoryMatrix_interval_frame {n : ℕ} (before after : ℕ → BinaryFloat)
    (base : ℕ) (h : ∀ a, base ≤ a → a<base+2*n*n → after a=before a) :
    memoryMatrix n base after=memoryMatrix n base before := by
  funext i j
  have hb := address_bounds (base:=base) i.isLt j.isLt
  apply Complex.ext
  · change realValue (after (address base n i.val j.val))=_
    rw [h _ (by omega) (by omega)]
    rfl
  · change realValue (after (address base n i.val j.val+1))=_
    rw [h _ (by omega) (by omega)]
    rfl

theorem SweepLayout.frameCopy_protected {ptr : SweepBuffers} {n : ℕ}
    (layout : SweepLayout ptr n) (s : MachineState CopyVM.copyProgram)
    (m source start : ℕ) (hbound : start+m ≤ n)
    (i : SweepBuffer) (hi : i≠.frame) (a : ℕ) (ha : InSweepBuffer ptr n i a) :
    (CopyVM.copyAfter s (FrameStorage.frameCopyConfig n m source ptr.frame start)).memory a=
      s.memory a := by
  apply frameCopy_memory_outside s n m source ptr.frame start hbound a
  exact layout.outside .frame i (Ne.symm hi) a ha

end SchurFormal.BFSPhysical
