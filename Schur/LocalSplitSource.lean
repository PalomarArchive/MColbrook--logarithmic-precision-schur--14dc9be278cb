module
public import Schur.LocalRankProbe
public import Schur.CheckedNewtonSource
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.SubdivisionValue SchurFormal.ComputedProjector SchurFormal.ActualSignIteration
attribute [local instance] Classical.propDecidable
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem localRankValue_some_stages (b N : ℕ) {m : ℕ} (R : ℝ)
    (horizontal : Bool) (cut : ℝ) (C : Matrix (Fin m) (Fin m) ℂ) (r : ℕ)
    (h : localRankValue b N R horizontal cut C=some r) :
    ∃Y,checkedNewtonOrbit b R (roundedInitialShift b horizontal C cut) N=some Y ∧
      matrixMagnitudeSafe R (roundedProjector b Y) ∧
      TraceRank.traceRank b m (RoundedSum.roundedTrace b (roundedProjector b Y))=some r ∧ r≤m := by
  simp only [localRankValue,optionDo_some_iff] at h
  obtain ⟨Y,hY,Pt,hPt,k,hk,hbody⟩ := h
  have pt := CheckedNewtonVM.guardedMatrix_some_info R (roundedProjector b Y) Pt hPt
  split_ifs at hbody with hr
  · have he : k=r := Option.some.inj hbody
    subst k
    refine ⟨Y,hY,pt.1,?_,hr⟩
    simpa only [pt.2] using hk

theorem localSplitValue_some_stages {cap m : ℕ} (tape : FairBitTape cap)
    (b N J ell width entryCap : ℕ) (R : ℝ) (horizontal : Bool) (cut : ℝ)
    (C : Matrix (Fin m) (Fin m) ℂ) (start used : ℕ) (out : LocalSplitResult m)
    (h : localSplitValue tape b N J ell width entryCap R horizontal cut C start used=some out) :
    ∃Y,checkedNewtonOrbit b R (roundedInitialShift b horizontal C cut) N=some Y ∧
      matrixMagnitudeSafe R (roundedProjector b Y) ∧
      TraceRank.traceRank b m (RoundedSum.roundedTrace b (roundedProjector b Y))=some out.rank.val ∧
      out.rank.val≤m :=
  localRankValue_some_stages b N R horizontal cut C out.rank.val
    (localSplitValue_some_probe tape b N J ell width entryCap R horizontal cut C start used out h)

#print axioms localRankValue_some_stages
#print axioms localSplitValue_some_stages
end SchurFormal.LocalSplitVM
