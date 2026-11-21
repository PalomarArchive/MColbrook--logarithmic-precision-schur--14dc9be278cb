module
public import Schur.LocalSplitValue
public import Schur.SourceLocalSplit
public section
namespace SchurFormal.SubdivisionValue
open MatrixNewton ActualSignIteration ShiftedSign ComputedProjector
set_option backward.isDefEq.respectTransparency false

/-- The literal deterministic prefix before a range packet can be requested.
This is an analysis function for the existing localSplitValue, not an extra call. -/
@[expose] noncomputable def localRankValue {m : ℕ}
    (b N : ℕ) (R : ℝ) (horizontal : Bool) (cut : ℝ)
    (C : Matrix (Fin m) (Fin m) ℂ) : Option ℕ := do
  let Y ← checkedNewtonOrbit b R (roundedInitialShift b horizontal C cut) N
  let Pt ← guardedMatrix R (roundedProjector b Y)
  let rank ← TraceRank.traceRank b m (RoundedSum.roundedTrace b Pt)
  if rank≤m then some rank else none

theorem localRankValue_some_le {m : ℕ} (b N : ℕ) (R : ℝ) (horizontal : Bool) (cut : ℝ)
    (C : Matrix (Fin m) (Fin m) ℂ) (r : ℕ)
    (h : localRankValue b N R horizontal cut C=some r) : r ≤ m := by
  simp only [localRankValue,optionDo_some_iff] at h
  obtain ⟨Y,hY,Pt,hPt,k,hk,hbody⟩ := h
  split_ifs at hbody with hr
  · have he := Option.some.inj hbody
    omega

theorem localSplitValue_some_probe {cap m : ℕ} (tape : FairBitTape cap)
    (b N J ell width entryCap : ℕ) (R : ℝ) (horizontal : Bool) (cut : ℝ)
    (C : Matrix (Fin m) (Fin m) ℂ) (start used : ℕ) (out : LocalSplitResult m)
    (h : localSplitValue tape b N J ell width entryCap R horizontal cut C start used=some out) :
    localRankValue b N R horizontal cut C=some out.rank.val := by
  simp only [localSplitValue,optionDo_some_iff] at h
  obtain ⟨Y,hY,Pt,hPt,r,hRank,hbody⟩ := h
  split_ifs at hbody with hr htrivial
  · have he := Option.some.inj hbody
    subst out
    simp [localRankValue,hY,hPt,hRank,hr,ite_true]
  · simp only [optionDo_some_iff,Option.some.injEq] at hbody
    obtain ⟨sample,hSample,Oh,hOh,A,hA,qr,hQR,Z,hZ,T,hT,hout⟩ := hbody
    subst out
    simp [localRankValue,hY,hPt,hRank,hr,ite_true]

theorem source_rank_probe {n m : ℕ} (b : ℕ)
    (K eta tau q R VG eps zeta t d : ℝ)
    (bud : SplitBudgets b n m K eta tau q R VG eps zeta t d)
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m→ℂ)
    (C : Matrix (Fin m) (Fin m) ℂ) (hCeq : C=similarDiagonal V lam)
    (horizontal : Bool) (cut : ℝ)
    (hC : spectralNorm C ≤ 3) (hc : |cut| ≤ 5)
    (hV : spectralNorm (V : Matrix (Fin m) (Fin m) ℂ)*
      spectralNorm ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ K)
    (hsep : ∀ i,eta/2 ≤ |(shiftedEigenvalues horizontal lam cut i).re|) :
    localRankValue b (scalarSignCountN (162/eta) (scalarSignCountJ K tau)) R horizontal cut C=
      some (projectorRangeRank V (shiftedEigenvalues horizontal lam cut)) := by
  have hB : 1 ≤ 162/eta := by
    apply (le_div_iff₀ bud.heta).mpr
    linarith [bud.heta2]
  obtain ⟨Y,hY,hYu,hYe⟩ := source_block_sign b bud.hb (by have hh := bud.hm; omega : 0 < m)
    V lam C hCeq horizontal cut K eta tau q R VG hC hc bud.hK bud.heta bud.heta2
    bud.htau bud.htau1 hV hsep bud.hkernel bud.hqsmall bud.hinverse bud.hstable bud.haccurate
    bud.hR bud.hKR bud.hBR (by linarith [bud.hVG]) bud.hVGR
  obtain ⟨hPg,hRank,hPe,hPn⟩ := guarded_projector_and_rank b bud.hb bud.hn bud.hm bud.hmn
    V (shiftedEigenvalues horizontal lam cut) Y K (162/eta) VG tau q R bud.hK hB
    (by linarith [bud.hVG]) bud.htau bud.htau1 hV bud.hkernel bud.hprojector bud.hrank
    bud.htauRank hYe bud.hR bud.hKR bud.hBR bud.hVGR
  have hr := projectorRangeRank_le V (shiftedEigenvalues horizontal lam cut)
  simp [localRankValue,hY,hPg,hRank,hr,ite_true]
end SchurFormal.SubdivisionValue
