module
public import Schur.LocalSplitSource
public import Schur.RangeZeroColumns
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.SubdivisionValue SchurFormal.ActualSignIteration SchurFormal.ComputedProjector
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

theorem localSplitValue_some_nontrivial {cap m : ℕ} (tape : FairBitTape cap)
    (b N J ell width entryCap : ℕ) (R : ℝ) (horizontal : Bool) (cut : ℝ)
    (C : Matrix (Fin m) (Fin m) ℂ) (start used : ℕ) (out : LocalSplitResult m)
    (hb : 2≤b) (hsmall : (m:ℝ)*roundingUnit b≤1/128)
    (h : localSplitValue tape b N J ell width entryCap R horizontal cut C start used=some out)
    (h0 : out.rank.val≠0) (hm : out.rank.val≠m) :
    ∃ (Y : Matrix (Fin m) (Fin m) ℂ) (O : Matrix (Fin m) (Fin out.rank.val) ℂ)
      (nextBit nextEntry : ℕ) (hr : out.rank.val≤m),
      checkedNewtonOrbit b R (roundedInitialShift b horizontal C cut) N=some Y ∧
      matrixMagnitudeSafe R (roundedProjector b Y) ∧
      TraceRank.traceRank b m (RoundedSum.roundedTrace b (roundedProjector b Y))=some out.rank.val ∧
      samplerMatrixAt tape start used entryCap b J ell width m out.rank.val=some (O,nextBit,nextEntry) ∧
      matrixMagnitudeSafe R (qrPadToSquare hr O) ∧
      matrixMagnitudeSafe R (roundedMatrixMul b (roundedProjector b Y) (qrPadToSquare hr O)) ∧
      matrixMagnitudeSafe R (qrHouseholderQ b (roundedMatrixMul b (roundedProjector b Y) (qrPadToSquare hr O))) ∧
      matrixMagnitudeSafe R (qrHouseholderR b (roundedMatrixMul b (roundedProjector b Y) (qrPadToSquare hr O))) ∧
      out.basis=qrHouseholderQ b (roundedMatrixMul b (roundedProjector b Y) (qrPadToSquare hr O)) ∧
      out.nextBit=nextBit ∧ out.nextEntry=nextEntry := by
  simp only [localSplitValue,optionDo_some_iff] at h
  obtain ⟨Y,hY,Pt,hPt,r,hRank,hbody⟩:=h
  split_ifs at hbody with hr htrivial
  · have he:=Option.some.inj hbody
    subst out
    exact False.elim (htrivial.elim h0 hm)
  · simp only [optionDo_some_iff,Option.some.injEq] at hbody
    obtain ⟨sample,hSample,Oh,hOh,X,hX,qr,hQR,Z,hZ,T,hT,hout⟩:=hbody
    have pt:=CheckedNewtonVM.guardedMatrix_some_info R (roundedProjector b Y) Pt hPt
    have oh:=CheckedNewtonVM.guardedMatrix_some_info R (qrPadToSquare hr sample.1) Oh hOh
    have xx:=CheckedNewtonVM.guardedMatrix_some_info R
      (qrPadToSquare hr (qrThinColumns hr (roundedMatrixMul b Pt Oh))) X hX
    have zz:=CheckedNewtonVM.guardedMatrix_some_info R qr.1 Z hZ
    have tt:=CheckedNewtonVM.guardedMatrix_some_info R qr.2 T hT
    have qrEq : qr=(qrHouseholderQ b X,qrHouseholderR b X):=
      Option.some.inj (hQR.symm.trans (qrHouseholderChecked_eq b hb hsmall X))
    have xEq : X=roundedMatrixMul b (roundedProjector b Y) (qrPadToSquare hr sample.1):=by
      rw [xx.2,pt.2,oh.2,paddedRangeProduct_eq_full]
    subst out
    refine ⟨Y,sample.1,sample.2.1,sample.2.2,hr,hY,pt.1,?_,hSample,oh.1,?_,?_,?_,?_,rfl,rfl⟩
    · simpa only [pt.2] using hRank
    · simpa only [pt.2,oh.2,paddedRangeProduct_eq_full] using xx.1
    · simpa only [qrEq,xEq] using zz.1
    · simpa only [qrEq,xEq] using tt.1
    · simpa only [qrEq,xEq] using zz.2

#print axioms localSplitValue_some_nontrivial
end SchurFormal.LocalSplitVM
