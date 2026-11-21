module
public import Schur.FrameCertificate
public import Schur.SourceLocalWitness
public import Schur.LocalSplitShape
public import Schur.SplitLocalCells
public section
namespace SchurFormal.SubdivisionValue
open MatrixNewton ActualSignIteration ShiftedSign ComputedProjector Gaussian RandomWordVM
set_option backward.isDefEq.respectTransparency false

theorem source_frame_certificate {cap n m : ℕ} (tape : FairBitTape cap)
    (controls : Controls) (S : Matrix (Fin n) (Fin n) ℂ)
    (offset start used : ℕ) (cell : CellSubdivision.Cell) (horizontal : Bool)
    (K eta tau q VG eps zeta t d g : ℝ)
    (bud : SplitBudgets controls.b n m K eta tau q controls.magnitude VG eps zeta t d)
    (hN : controls.newtonCount=scalarSignCountN (162/eta) (scalarSignCountJ K tau))
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m→ℂ)
    (lam0 : Fin n→ℂ) (labels : Fin m→Fin n)
    (C : Matrix (Fin m) (Fin m) ℂ) (hExtract : extractBlockValue S offset m=some C)
    (hCeq : C=similarDiagonal V lam)
    (hC : spectralNorm C ≤ 3) (hc : |cell.midpoint horizontal| ≤ 5)
    (hV : spectralNorm (V : Matrix (Fin m) (Fin m) ℂ)*
      spectralNorm ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ K)
    (hsep : ∀ i,eta/2 ≤ |(shiftedEigenvalues horizontal lam (cell.midpoint horizontal) i).re|)
    (hinj : Function.Injective lam)
    (hgap : ∀ i j,i≠j → g/2 ≤ ‖lam i-lam j‖)
    (hgap0 : ∀ i j,i≠j → g ≤ ‖lam0 i-lam0 j‖)
    (hmatch : ∀ i,‖lam i-lam0 (labels i)‖ ≤ eta/4)
    (hcell : ∀ i,cell.contains (lam0 (labels i)))
    (hg : 0 < g) (hq : q ≤ d/128)
    (hdb : d ≤ eta/(16*(n : ℝ)*K)) (hegb : eta ≤ g/(64*(n : ℝ)))
    (hVGbound : (n : ℝ)*(Nat.ceil (Real.sqrt (controls.ell : ℝ)) : ℝ) ≤ VG)
    (hreserve : ¬(projectorRangeRank V (shiftedEigenvalues horizontal lam (cell.midpoint horizontal))=0 ∨
        projectorRangeRank V (shiftedEigenvalues horizontal lam (cell.midpoint horizontal))=m) →
      used+m*projectorRangeRank V (shiftedEigenvalues horizontal lam (cell.midpoint horizontal)) ≤ controls.entryCap)
    (hpacket : ¬(projectorRangeRank V (shiftedEigenvalues horizontal lam (cell.midpoint horizontal))=0 ∨
        projectorRangeRank V (shiftedEigenvalues horizontal lam (cell.midpoint horizontal))=m) →
      RangeSampleWitness m (projectorRangeRank V (shiftedEigenvalues horizontal lam (cell.midpoint horizontal)))
        controls.b controls.seriesCount controls.ell controls.wordWidth
        (Matrix.toEuclideanCLM (n:=Fin m) (𝕜:=ℂ) (spectralCutProjector C horizontal (cell.midpoint horizontal)))
        zeta t (segmentTape tape start
          ((m*projectorRangeRank V (shiftedEigenvalues horizontal lam (cell.midpoint horizontal)))*
            (controls.wordWidth+controls.wordWidth)))) :
    ∃ out : LocalSplitResult m,
      localSplitValue tape controls.b controls.newtonCount controls.seriesCount controls.ell
        controls.wordWidth controls.entryCap controls.magnitude horizontal (cell.midpoint horizontal)
        C start used=some out ∧
      FrameCertificate S lam0 eta q d
        ⟨offset,⟨m,cell⟩,out.basis,splitChildren ⟨m,cell⟩ horizontal out.rank⟩ := by
  obtain ⟨out,Z,hout,hrank,hZ,hClose,hDiscard,hAlign⟩ := source_local_split_of_rangeWitness
    tape controls.b controls.seriesCount controls.ell controls.wordWidth controls.entryCap start used
    K eta tau q controls.magnitude VG eps zeta t d bud V lam C hCeq horizontal
    (cell.midpoint horizontal) hC hc hV hsep hinj hVGbound hreserve hpacket
  have hout' : localSplitValue tape controls.b controls.newtonCount controls.seriesCount controls.ell
      controls.wordWidth controls.entryCap controls.magnitude horizontal (cell.midpoint horizontal)
      C start used=some out := by rw [hN]; exact hout
  refine ⟨out,hout',C,Z,hExtract,hZ,hClose,?_,?_⟩
  · rw [maskedValue_splitChildren_norm]
    exact hDiscard
  · intro raw hraw
    apply split_local_cells (by have hh := bud.hm; omega) bud.hmn V lam lam0 labels cell horizontal
      K g eta d q out.rank Z raw bud.hK hg bud.heta bud.hd hV hinj hgap hgap0 hmatch hcell hsep
      (by rw [← hCeq]; exact hC) hZ (by rw [← hCeq]; exact hraw) hq hrank
    · intro ht
      have hb := localSplitValue_trivial_basis tape controls.b controls.newtonCount controls.seriesCount
        controls.ell controls.wordWidth controls.entryCap controls.magnitude horizontal
        (cell.midpoint horizontal) C start used out hout' ht
      simpa only [hb] using hClose
    · intro ht
      obtain ⟨Z0,hZ0,hZZ0,hspace,hzero⟩ := hAlign ht
      exact ⟨Z0,hZ0,hZZ0,hspace,by rw [← hCeq]; exact hzero⟩
    · exact hdb
    · exact hegb
end SchurFormal.SubdivisionValue
