module
public import Schur.LocalRankProbe
public section
namespace SchurFormal.SubdivisionValue
open ActualSignIteration ComputedProjector
set_option backward.isDefEq.respectTransparency false

theorem localRankValue_stages {m : ℕ} (b N : ℕ) (R : ℝ) (horizontal : Bool) (cut : ℝ)
    (C : Matrix (Fin m) (Fin m) ℂ) (r : ℕ)
    (h : localRankValue b N R horizontal cut C=some r) :
    ∃ Y Pt : Matrix (Fin m) (Fin m) ℂ,
      checkedNewtonOrbit b R (roundedInitialShift b horizontal C cut) N=some Y ∧
      guardedMatrix R (roundedProjector b Y)=some Pt ∧
      TraceRank.traceRank b m (RoundedSum.roundedTrace b Pt)=some r ∧ r ≤ m := by
  simp only [localRankValue,optionDo_some_iff] at h
  obtain ⟨Y,hY,Pt,hPt,k,hRank,hbody⟩ := h
  split_ifs at hbody with hr
  · have he : k=r := Option.some.inj hbody
    subst k
    exact ⟨Y,Pt,hY,hPt,hRank,hr⟩

theorem localSplitValue_suffix {cap m : ℕ} (tape : FairBitTape cap)
    (b N J ell width entryCap : ℕ) (R : ℝ) (horizontal : Bool) (cut : ℝ)
    (C Y Pt : Matrix (Fin m) (Fin m) ℂ) (start used r : ℕ) (hr : r ≤ m)
    (hY : checkedNewtonOrbit b R (roundedInitialShift b horizontal C cut) N=some Y)
    (hPt : guardedMatrix R (roundedProjector b Y)=some Pt)
    (hRank : TraceRank.traceRank b m (RoundedSum.roundedTrace b Pt)=some r) :
    localSplitValue tape b N J ell width entryCap R horizontal cut C start used=
      (if r=0 ∨ r=m then some ⟨⟨r,Nat.lt_succ_of_le hr⟩,1,start,used⟩
      else do
        let sample ← samplerMatrixAt tape start used entryCap b J ell width m r
        let Oh ← guardedMatrix R (qrPadToSquare hr sample.1)
        let A ← guardedMatrix R (qrPadToSquare hr
          (qrThinColumns hr (roundedMatrixMul b Pt Oh)))
        let qr ← qrHouseholderChecked b A
        let Z ← guardedMatrix R qr.1
        let _ ← guardedMatrix R qr.2
        some ⟨⟨r,Nat.lt_succ_of_le hr⟩,Z,sample.2.1,sample.2.2⟩) := by
  simp [localSplitValue,hY,hPt,hRank,hr]
end SchurFormal.SubdivisionValue
