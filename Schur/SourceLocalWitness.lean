module
public import Schur.RangeWitnessValue
public import Schur.ProjectorUniqueness
public section
namespace SchurFormal.SubdivisionValue
open MatrixNewton ActualSignIteration ShiftedSign ComputedProjector RectangularRange Gaussian RandomWordVM
set_option backward.isDefEq.respectTransparency false

theorem source_local_split_of_rangeWitness {cap n m : ℕ} (tape : FairBitTape cap)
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
    (hinj : Function.Injective lam)
    (hVGbound : (n : ℝ)*(Nat.ceil (Real.sqrt (ell : ℝ)) : ℝ) ≤ VG)
    (hreserve : ¬((projectorRangeRank V (shiftedEigenvalues horizontal lam cut))=0 ∨ (projectorRangeRank V (shiftedEigenvalues horizontal lam cut))=m) → used+m*(projectorRangeRank V (shiftedEigenvalues horizontal lam cut)) ≤ entryCap)
    (hpacket : ¬((projectorRangeRank V (shiftedEigenvalues horizontal lam cut))=0 ∨ (projectorRangeRank V (shiftedEigenvalues horizontal lam cut))=m) →
      RangeSampleWitness m (projectorRangeRank V (shiftedEigenvalues horizontal lam cut)) b J ell width
        (Matrix.toEuclideanCLM (n:=Fin m) (𝕜:=ℂ) (spectralCutProjector C horizontal cut))
        zeta t (segmentTape tape start ((m*(projectorRangeRank V (shiftedEigenvalues horizontal lam cut)))*(width+width)))) :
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
  apply source_local_split tape b J ell width entryCap start used
    K eta tau q R VG eps zeta t d bud V lam C hCeq horizontal cut hC hc hV hsep
  intro ht
  have hw := hpacket ht
  rw [spectralCutProjector_eq C horizontal cut V lam hCeq hinj] at hw
  exact rangeSampleWitness_to_value tape b J ell width entryCap start used
    (projectorRangeRank_le V (shiftedEigenvalues horizontal lam cut)) bud.hmn
    (negativeProjector V (shiftedEigenvalues horizontal lam cut)) VG zeta t bud.hzeta
    hVGbound (hreserve ht) hw

end SchurFormal.SubdivisionValue
