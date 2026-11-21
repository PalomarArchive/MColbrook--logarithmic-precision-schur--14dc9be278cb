module
public import Schur.SourceRangeDiscard
public import Schur.LocalSplitExecution
public import Schur.TrivialRanks
public section
namespace SchurFormal.SubdivisionValue
open MatrixNewton ActualSignIteration ShiftedSign ComputedProjector RectangularRange
set_option backward.isDefEq.respectTransparency false

/-- These are inequalities in the printed schedule, specialised to one block. -/
structure SplitBudgets (b n m : ℕ) (K eta tau q R VG eps zeta t d : ℝ) : Prop where
  hb : 2 ≤ b
  hn : 1 ≤ n
  hm : 1 ≤ m
  hmn : m ≤ n
  hK : 1 ≤ K
  heta : 0 < eta
  heta2 : eta ≤ 2
  htau : 0 < tau
  htau1 : tau < 1
  hVG : 1 ≤ VG
  heps : 0 ≤ eps
  heps1 : eps ≤ 1
  hzeta : 0 ≤ zeta
  ht : 0 < t
  hd : 0 ≤ d
  hd1 : d ≤ 1
  hepsd : eps ≤ t*d/64
  hkernel : (2 : ℝ)^20*(m : ℝ)^6*roundingUnit b ≤ q
  hq : 0 ≤ q
  hqsmall : q ≤ 1/4
  hinverse : q ≤ 1/(16*(K*(162/eta))^2)
  hstable : q ≤ 1/((2 : ℝ)^31*
    ((scalarSignCountN (162/eta) (scalarSignCountJ K tau) : ℝ)+1)*K^8*(162/eta)^16)
  haccurate : q ≤ tau/((2 : ℝ)^16*
    ((scalarSignCountN (162/eta) (scalarSignCountJ K tau) : ℝ)+1)*K^5*(162/eta)^9)
  hprojector : q ≤ tau/(4*(K+1))
  hrank : q ≤ 1/(64*(n : ℝ)*K)
  htauRank : tau ≤ 1/(16*(n : ℝ))
  htauRange : tau ≤ eps/(4*VG)
  hzetaRange : zeta ≤ eps/(16*K*(n : ℝ))
  hqRange : q ≤ eps/(32*K*VG)
  hR : 2 ≤ R
  hKR : K ≤ R
  hBR : 162/eta ≤ R
  hVGR : VG ≤ R

/-- An ideal matrix is an analysis witness for an actual accepted finite packet. -/
@[expose] noncomputable def RangePacketGood {cap m : ℕ} (tape : FairBitTape cap)
    (b J ell width entryCap start used n r : ℕ)
    (P : Matrix (Fin m) (Fin m) ℂ) (VG zeta t : ℝ) : Prop :=
  ∃ O Oh : Matrix (Fin m) (Fin r) ℂ, ∃ nextBit nextEntry : ℕ,
    samplerMatrixAt tape start used entryCap b J ell width m r=some (Oh,nextBit,nextEntry) ∧
    qrRectangularNorm O ≤ VG ∧
    qrRectangularNorm (Oh-O) ≤ (n : ℝ)*zeta ∧
    ∀ x,t*‖x‖ ≤ ‖rectangularCLM (P*O) x‖

theorem lowerLeftMask_trivial_rank {m : ℕ} (r : ℕ) (hr : r=0 ∨ r=m)
    (A : Matrix (Fin m) (Fin m) ℂ) :
    RangeAlignment.lowerLeftMask (fun i => decide (i.val < r)) A=0 := by
  ext i j
  rcases hr with h|h
  · simp [RangeAlignment.lowerLeftMask,entryMask,h]
  · simp [RangeAlignment.lowerLeftMask,entryMask,h,i.isLt,j.isLt]

/-- The actual finite local call succeeds and has the comparison frame required
by the deterministic proof. No QR, Newton-step, trace or guard premise occurs. -/
theorem source_local_split {cap n m : ℕ} (tape : FairBitTape cap)
    (b J ell width entryCap start used : ℕ)
    (K eta tau q R VG eps zeta t d : ℝ)
    (bud : SplitBudgets b n m K eta tau q R VG eps zeta t d)
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m→ℂ)
    (C : Matrix (Fin m) (Fin m) ℂ) (hCeq : C=similarDiagonal V lam)
    (horizontal : Bool) (cut : ℝ)
    (hC : spectralNorm C ≤ 3) (hc : |cut| ≤ 5)
    (hV : spectralNorm (V : Matrix (Fin m) (Fin m) ℂ)*
      spectralNorm ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ K)
    (hsep : ∀ i,eta/2 ≤ |(shiftedEigenvalues horizontal lam cut i).re|)
    (hpacket : ¬(projectorRangeRank V (shiftedEigenvalues horizontal lam cut)=0 ∨
        projectorRangeRank V (shiftedEigenvalues horizontal lam cut)=m) →
      RangePacketGood tape b J ell width entryCap start used n
        (projectorRangeRank V (shiftedEigenvalues horizontal lam cut))
        (negativeProjector V (shiftedEigenvalues horizontal lam cut)) VG zeta t) :
    ∃ out : LocalSplitResult m, ∃ Z : Matrix (Fin m) (Fin m) ℂ,
      localSplitValue tape b (scalarSignCountN (162/eta) (scalarSignCountJ K tau))
        J ell width entryCap R horizontal cut C start used=some out ∧
      out.rank.val=projectorRangeRank V (shiftedEigenvalues horizontal lam cut) ∧
      Z ∈ Matrix.unitaryGroup (Fin m) ℂ ∧
      spectralNorm (out.basis-Z) ≤ q ∧
      spectralNorm (RangeAlignment.lowerLeftMask (fun i => decide (i.val < out.rank.val))
        (Z.conjTranspose*C*Z)) ≤ 9*d/16 ∧
      (¬(out.rank.val=0 ∨ out.rank.val=m) →
        ∃ Z0 : Matrix (Fin m) (Fin m) ℂ,
          Z0 ∈ Matrix.unitaryGroup (Fin m) ℂ ∧
          spectralNorm (Z0-Z) ≤ 3*d/32 ∧
          RangeAlignment.selectedFrameSpace Z0 (fun i => decide (i.val < out.rank.val)) =
            (Matrix.toEuclideanCLM (n:=Fin m) (𝕜:=ℂ)
              (negativeProjector V (shiftedEigenvalues horizontal lam cut))).range ∧
          RangeAlignment.lowerLeftMask (fun i => decide (i.val < out.rank.val))
            (Z0.conjTranspose*C*Z0)=0) := by
  let shifted := shiftedEigenvalues horizontal lam cut
  let P := negativeProjector V shifted
  let r := projectorRangeRank V shifted
  have hr : r ≤ m := projectorRangeRank_le V shifted
  let rank : Fin (m+1) := ⟨r,by omega⟩
  have hB : 1 ≤ 162/eta := by
    apply (le_div_iff₀ bud.heta).mpr
    linarith [bud.heta2]
  obtain ⟨Y,hY,hYu,hYe⟩ := source_block_sign b bud.hb (by have hh := bud.hm; omega : 0 < m)
    V lam C hCeq horizontal cut K eta tau q R VG hC hc bud.hK bud.heta bud.heta2
    bud.htau bud.htau1 hV hsep bud.hkernel bud.hqsmall bud.hinverse bud.hstable bud.haccurate
    bud.hR bud.hKR bud.hBR (by linarith [bud.hVG]) bud.hVGR
  obtain ⟨hPg,hRank,hPe,hPn⟩ := guarded_projector_and_rank b bud.hb bud.hn bud.hm bud.hmn
    V shifted Y K (162/eta) VG tau q R bud.hK hB (by linarith [bud.hVG]) bud.htau bud.htau1
    hV bud.hkernel bud.hprojector bud.hrank bud.htauRank hYe
    bud.hR bud.hKR bud.hBR bud.hVGR
  have hPnorm : spectralNorm P ≤ K := negativeProjector_norm_le V shifted K hV
  have hPerr : spectralNorm (roundedProjector b Y-P) ≤ tau := by
    have hh : tau/2 ≤ tau := by linarith [bud.htau]
    exact hPe.le.trans hh
  by_cases htrivial : r=0 ∨ r=m
  · have hlocal := localSplitValue_trivial tape b _ J ell width entryCap R horizontal cut
      C Y start used rank hY hPg hRank htrivial
    refine ⟨⟨rank,1,start,used⟩,1,hlocal,rfl,?_,?_,?_,?_⟩
    · exact ⟨by simp,by simp⟩
    · simp only [sub_self,spectralNorm_zero]
      exact bud.hq
    · rw [lowerLeftMask_trivial_rank r htrivial]
      simp only [spectralNorm_zero]
      exact div_nonneg (mul_nonneg (by norm_num) bud.hd) (by norm_num)
    · intro hn
      exact False.elim (hn htrivial)
  · obtain ⟨O,Oh,nextBit,nextEntry,hSample,hO,hOh,hLower⟩ := hpacket htrivial
    obtain ⟨hOhg,hAg,hQR,hQg,hRg⟩ := source_range_guards b bud.hb bud.hm hr n bud.hn
      P (roundedProjector b Y) O Oh K (162/eta) VG q tau zeta eps R
      bud.hK hB bud.hVG bud.hq bud.htau.le bud.hzeta bud.heps bud.heps1
      bud.hkernel bud.hqsmall hPnorm hPerr hO hOh bud.htauRange bud.hzetaRange bud.hqRange
      bud.hR bud.hKR bud.hBR bud.hVGR
    have hcomm : C*P=P*C := by
      rw [hCeq]
      exact shifted_projector_commutes horizontal V lam cut
    obtain ⟨Z,Z0,hZ,hZ0,hQZ,hZZ0,hspan,hzero,hdiscard⟩ :=
      source_range_discard b bud.hb hr n bud.hm C P (roundedProjector b Y) O Oh
        K VG q tau zeta eps t d bud.hK bud.hVG bud.hq bud.htau.le bud.hzeta
        bud.heps bud.heps1 bud.ht bud.hd bud.hd1 bud.hepsd bud.hn
        bud.hkernel bud.hqsmall hPnorm hPerr hO hOh bud.htauRange bud.hzetaRange bud.hqRange
        rfl hLower hC hcomm
    let A := qrPadToSquare hr (roundedRangeProduct b hr (roundedProjector b Y) Oh)
    have hlocal := localSplitValue_range tape b _ J ell width entryCap R horizontal cut
      C Y start used nextBit nextEntry rank hr Oh (qrHouseholderQ b A) (qrHouseholderR b A)
      hY hPg hRank htrivial hSample hOhg hAg hQR hQg hRg
    refine ⟨⟨rank,qrHouseholderQ b A,nextBit,nextEntry⟩,Z,hlocal,rfl,hZ,hQZ,hdiscard,?_⟩
    intro _
    exact ⟨Z0,hZ0,hZZ0,hspan,hzero⟩
end SchurFormal.SubdivisionValue
