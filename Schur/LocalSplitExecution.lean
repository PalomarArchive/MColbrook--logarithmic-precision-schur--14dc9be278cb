module
public import Schur.SubdivisionStructure
public import Schur.SourceBlockSign
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false
open ActualSignIteration

theorem localSplitValue_trivial {cap m : ℕ} (tape : FairBitTape cap)
    (b N J ell width entryCap : ℕ) (R : ℝ) (horizontal : Bool) (cut : ℝ)
    (C Y : Matrix (Fin m) (Fin m) ℂ) (start used : ℕ) (rank : Fin (m+1))
    (hsign : checkedNewtonOrbit b R (roundedInitialShift b horizontal C cut) N=some Y)
    (hP : guardedMatrix R (ComputedProjector.roundedProjector b Y)=
      some (ComputedProjector.roundedProjector b Y))
    (hrank : TraceRank.traceRank b m
      (RoundedSum.roundedTrace b (ComputedProjector.roundedProjector b Y))=some rank.val)
    (htrivial : rank.val=0 ∨ rank.val=m) :
    localSplitValue tape b N J ell width entryCap R horizontal cut C start used=
      some ⟨rank,1,start,used⟩ := by
  have hr : rank.val≤m := Nat.le_of_lt_succ rank.isLt
  have ht : rank=0 ∨ rank.val=m := by simpa using htrivial
  simp [localSplitValue,hsign,hP,hrank,hr,ht]

theorem localSplitValue_range {cap m : ℕ} (tape : FairBitTape cap)
    (b N J ell width entryCap : ℕ) (R : ℝ) (horizontal : Bool) (cut : ℝ)
    (C Y : Matrix (Fin m) (Fin m) ℂ) (start used nextBit nextEntry : ℕ) (rank : Fin (m+1))
    (hr : rank.val≤m)
    (Oh : Matrix (Fin m) (Fin rank.val) ℂ) (Z T : Matrix (Fin m) (Fin m) ℂ)
    (hsign : checkedNewtonOrbit b R (roundedInitialShift b horizontal C cut) N=some Y)
    (hP : guardedMatrix R (ComputedProjector.roundedProjector b Y)=
      some (ComputedProjector.roundedProjector b Y))
    (hrank : TraceRank.traceRank b m
      (RoundedSum.roundedTrace b (ComputedProjector.roundedProjector b Y))=some rank.val)
    (hnontrivial : ¬(rank.val=0 ∨ rank.val=m))
    (hsample : samplerMatrixAt tape start used entryCap b J ell width m rank.val=
      some (Oh,nextBit,nextEntry))
    (hOh : guardedMatrix R (qrPadToSquare hr Oh)=some (qrPadToSquare hr Oh))
    (hA : guardedMatrix R (qrPadToSquare hr
      (roundedRangeProduct b hr (ComputedProjector.roundedProjector b Y) Oh))=
      some (qrPadToSquare hr (roundedRangeProduct b hr (ComputedProjector.roundedProjector b Y) Oh)))
    (hQR : qrHouseholderChecked b
      (qrPadToSquare hr (roundedRangeProduct b hr (ComputedProjector.roundedProjector b Y) Oh))=
      some (Z,T))
    (hZ : guardedMatrix R Z=some Z) (hT : guardedMatrix R T=some T) :
    localSplitValue tape b N J ell width entryCap R horizontal cut C start used=
      some ⟨rank,Z,nextBit,nextEntry⟩ := by
  have ht : ¬(rank=0 ∨ rank.val=m) := by simpa using hnontrivial
  simp only [roundedRangeProduct] at hA hQR
  simp [localSplitValue,hsign,hP,hrank,hr,ht,hsample,hOh,hA,hQR,hZ,hT]
end SchurFormal.SubdivisionValue
