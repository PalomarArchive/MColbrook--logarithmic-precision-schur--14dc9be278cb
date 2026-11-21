module
public import Schur.AlignedChildCells
public import Schur.PartitionCellAssembly
public section
namespace SchurFormal.SubdivisionValue
open MatrixNewton ComputedProjector ShiftedSign CellSubdivision
set_option backward.isDefEq.respectTransparency false

theorem split_local_cells {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m→ℂ)
    (lam0 : Fin n→ℂ) (labels : Fin m→Fin n)
    (cell : Cell) (horizontal : Bool) (K g eta d q : ℝ)
    (rank : Fin (m+1)) (Z raw : Matrix (Fin m) (Fin m) ℂ)
    (hK : 1 ≤ K) (hg : 0 < g) (heta : 0 < eta) (hd : 0 ≤ d)
    (hV : spectralNorm (V : Matrix (Fin m) (Fin m) ℂ)*
      spectralNorm ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ K)
    (hinj : Function.Injective lam)
    (hgap : ∀ i j,i≠j → g/2 ≤ ‖lam i-lam j‖)
    (hgap0 : ∀ i j,i≠j → g ≤ ‖lam0 i-lam0 j‖)
    (hmatch : ∀ i,‖lam i-lam0 (labels i)‖ ≤ eta/4)
    (hcell : ∀ i,cell.contains (lam0 (labels i)))
    (hsep : ∀ i,eta/2 ≤ |(shiftedEigenvalues horizontal lam (cell.midpoint horizontal) i).re|)
    (hC : spectralNorm (similarDiagonal V lam) ≤ 3)
    (hZ : Z ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hraw : spectralNorm (raw-Z.conjTranspose*similarDiagonal V lam*Z) ≤ 12*q)
    (hq : q ≤ d/128)
    (hrank : rank.val=projectorRangeRank V (shiftedEigenvalues horizontal lam (cell.midpoint horizontal)))
    (htrivial : rank.val=0 ∨ rank.val=m → spectralNorm (1-Z) ≤ q)
    (halign : ¬(rank.val=0 ∨ rank.val=m) →
      ∃ Z0 : Matrix (Fin m) (Fin m) ℂ,
        Z0 ∈ Matrix.unitaryGroup (Fin m) ℂ ∧
        spectralNorm (Z0-Z) ≤ 3*d/32 ∧
        RangeAlignment.selectedFrameSpace Z0 (fun i => decide (i.val < rank.val))=
          (Matrix.toEuclideanCLM (n:=Fin m) (𝕜:=ℂ)
            (negativeProjector V (shiftedEigenvalues horizontal lam (cell.midpoint horizontal)))).range ∧
        RangeAlignment.lowerLeftMask (fun i => decide (i.val < rank.val))
          (Z0.conjTranspose*similarDiagonal V lam*Z0)=0)
    (hdb : d ≤ eta/(16*(n : ℝ)*K)) (hegb : eta ≤ g/(64*(n : ℝ))) :
    BlockSpectralCells
      (maskedValue (splitChildren ⟨m,cell⟩ horizontal rank) raw)
      (splitChildren ⟨m,cell⟩ horizontal rank) lam0 eta := by
  rcases rank with ⟨r,hr⟩
  by_cases h0 : r=0
  · have hClose := htrivial (Or.inl h0)
    have hRank : projectorRangeRank V (shiftedEigenvalues horizontal lam (cell.midpoint horizontal))=0 :=
      hrank.symm.trans h0
    simp only [splitChildren,h0,ite_true,maskedValue_singleton]
    apply blockSpectralCells_singleton
    exact trivial_child_cell hm hmn V lam lam0 labels cell horizontal false K g eta d q Z raw
      hK hg heta hd hV hinj hgap hgap0 hmatch hcell hsep hC hZ hClose hraw hq hRank hdb hegb
  by_cases hfull : r=m
  · have hClose := htrivial (Or.inr hfull)
    have hRank : projectorRangeRank V (shiftedEigenvalues horizontal lam (cell.midpoint horizontal))=m :=
      hrank.symm.trans hfull
    simp only [splitChildren,Fin.val_mk,ite_eq_right h0,ite_eq_left hfull,maskedValue_singleton]
    apply blockSpectralCells_singleton
    exact trivial_child_cell hm hmn V lam lam0 labels cell horizontal true K g eta d q Z raw
      hK hg heta hd hV hinj hgap hgap0 hmatch hcell hsep hC hZ hClose hraw hq hRank hdb hegb
  have hnt : ¬(r=0 ∨ r=m) := by tauto
  obtain ⟨Z0,hZ0,hclose,hspace,hzero⟩ := halign hnt
  obtain ⟨s,heq⟩ : ∃ s,m=r+s := ⟨m-r,by omega⟩
  subst m
  have hr0 : 0 < r := by omega
  have hs0 : 0 < s := by omega
  have hleft := aligned_prefix_cell V lam lam0 labels cell horizontal K g eta d q Z Z0 raw
    hK hg heta hd hV hinj hgap hgap0 hmatch hcell hsep hC hZ hZ0 hclose hraw hq hspace hzero
    hdb hegb hr0 (by omega)
  have hright := aligned_suffix_cell V lam lam0 labels cell horizontal K g eta d q Z Z0 raw
    hK hg heta hd hV hinj hgap hgap0 hmatch hcell hsep hC hZ hZ0 hclose hraw hq hspace hzero
    hdb hegb hs0 (by omega)
  let eL : Fin r ↪ Fin (r+s) :=
    ⟨Fin.castAdd s,by intro a b h; apply Fin.ext; exact congrArg (fun x : Fin (r+s) => x.val) h⟩
  let eR : Fin s ↪ Fin (r+s) :=
    ⟨Fin.natAdd r,by intro a b h; apply Fin.ext; have hh := congrArg Fin.val h; dsimp at hh; omega⟩
  have hL := splitChildren_submatrix_same_side (⟨r+s,cell⟩ : BlockNode) horizontal
    (⟨r,hr⟩ : Fin (r+s+1)) raw eL true (by intro j; simpa [eL] using j.isLt)
  have hR := splitChildren_submatrix_same_side (⟨r+s,cell⟩ : BlockNode) horizontal
    (⟨r,hr⟩ : Fin (r+s+1)) raw eR false (by intro j; simp [eR])
  have hleft' : SpectralCellInvariant
      ((maskedValue (splitChildren ⟨r+s,cell⟩ horizontal ⟨r,hr⟩) raw).submatrix
        (Fin.castAdd s) (Fin.castAdd s)) (cell.bisect horizontal true) lam0 eta := by
    change SpectralCellInvariant
      ((maskedValue (splitChildren ⟨r+s,cell⟩ horizontal ⟨r,hr⟩) raw).submatrix eL eL)
      (cell.bisect horizontal true) lam0 eta
    rw [hL]
    exact hleft
  have hright' : SpectralCellInvariant
      ((maskedValue (splitChildren ⟨r+s,cell⟩ horizontal ⟨r,hr⟩) raw).submatrix
        (Fin.natAdd r) (Fin.natAdd r)) (cell.bisect horizontal false) lam0 eta := by
    change SpectralCellInvariant
      ((maskedValue (splitChildren ⟨r+s,cell⟩ horizontal ⟨r,hr⟩) raw).submatrix eR eR)
      (cell.bisect horizontal false) lam0 eta
    rw [hR]
    exact hright
  have hout := blockSpectralCells_pair
    (maskedValue (splitChildren ⟨r+s,cell⟩ horizontal ⟨r,hr⟩) raw)
    (cell.bisect horizontal true) (cell.bisect horizontal false) lam0 eta hleft' hright'
  simpa only [splitChildren,Fin.val_mk,ite_eq_right h0,ite_eq_right hfull,Nat.add_sub_cancel_left] using hout
end SchurFormal.SubdivisionValue
