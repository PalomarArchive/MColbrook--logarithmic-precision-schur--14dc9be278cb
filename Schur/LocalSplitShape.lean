module
public import Schur.LocalSplitCounters
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

theorem localSplitValue_trivial_basis {cap m : ℕ} (tape : FairBitTape cap)
    (b N J ell width entryCap : ℕ) (R : ℝ) (horizontal : Bool) (cut : ℝ)
    (C : Matrix (Fin m) (Fin m) ℂ) (start used : ℕ) (out : LocalSplitResult m)
    (h : localSplitValue tape b N J ell width entryCap R horizontal cut C start used=some out)
    (ht : out.rank.val=0 ∨ out.rank.val=m) : out.basis=1 := by
  simp only [localSplitValue,optionDo_some_iff] at h
  obtain ⟨Y,hY,Pt,hPt,r,hRank,hbody⟩ := h
  split_ifs at hbody with hr htrivial
  · have he := Option.some.inj hbody
    subst out
    rfl
  · simp only [optionDo_some_iff,Option.some.injEq] at hbody
    obtain ⟨sample,hSample,Oh,hOh,A,hA,qr,hQR,Z,hZ,T,hT,hout⟩ := hbody
    subst out
    exact False.elim (htrivial ht)
end SchurFormal.SubdivisionValue
