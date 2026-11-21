module
public import Schur.AlignedChildSpectrum
public import Schur.ChildPerturbationValue
public import Schur.SpectralCellInvariant
public import Schur.TrivialRanks
public section
namespace SchurFormal.SubdivisionValue
open MatrixNewton ComputedProjector ShiftedSign CellSubdivision
set_option backward.isDefEq.respectTransparency false

section
variable {n r s : ℕ}
variable (V : (Matrix (Fin (r+s)) (Fin (r+s)) ℂ)ˣ)
variable (lam : Fin (r+s)→ℂ) (lam0 : Fin n→ℂ) (labels : Fin (r+s)→Fin n)
variable (cell : Cell) (horizontal : Bool) (K g eta d q : ℝ)
variable (Z Z0 raw : Matrix (Fin (r+s)) (Fin (r+s)) ℂ)
variable (hK : 1 ≤ K) (hg : 0 < g) (heta : 0 < eta) (hd : 0 ≤ d)
variable (hV : spectralNorm (V : Matrix (Fin (r+s)) (Fin (r+s)) ℂ)*
  spectralNorm ((V : Matrix (Fin (r+s)) (Fin (r+s)) ℂ)⁻¹) ≤ K)
variable (hinj : Function.Injective lam)
variable (hgap : ∀ i j,i≠j → g/2 ≤ ‖lam i-lam j‖)
variable (hgap0 : ∀ i j,i≠j → g ≤ ‖lam0 i-lam0 j‖)
variable (hmatch : ∀ i,‖lam i-lam0 (labels i)‖ ≤ eta/4)
variable (hcell : ∀ i,cell.contains (lam0 (labels i)))
variable (hsep : ∀ i,eta/2 ≤ |(shiftedEigenvalues horizontal lam (cell.midpoint horizontal) i).re|)
variable (hC : spectralNorm (similarDiagonal V lam) ≤ 3)
variable (hZ : Z ∈ Matrix.unitaryGroup (Fin (r+s)) ℂ)
variable (hZ0 : Z0 ∈ Matrix.unitaryGroup (Fin (r+s)) ℂ)
variable (hclose : spectralNorm (Z0-Z) ≤ 3*d/32)
variable (hraw : spectralNorm (raw-Z.conjTranspose*similarDiagonal V lam*Z) ≤ 12*q)
variable (hq : q ≤ d/128)
variable (hspace : RangeAlignment.selectedFrameSpace Z0 (fun i => decide (i.val < r))=
  (Matrix.toEuclideanCLM (n:=Fin (r+s)) (𝕜:=ℂ)
    (negativeProjector V (shiftedEigenvalues horizontal lam (cell.midpoint horizontal)))).range)
variable (hzero : RangeAlignment.lowerLeftMask (fun i => decide (i.val < r))
  (Z0.conjTranspose*similarDiagonal V lam*Z0)=0)
variable (hdb : d ≤ eta/(16*(n : ℝ)*K)) (hegb : eta ≤ g/(64*(n : ℝ)))

include V lam labels K g d q Z Z0 hK hg heta hd hV hinj hgap hgap0 hmatch hcell hsep hC hZ hZ0 hclose hraw hq hspace hzero hdb hegb

theorem aligned_prefix_cell (hr : 0 < r) (hrn : r ≤ n) :
    SpectralCellInvariant
      (raw.submatrix (Fin.castAdd s) (Fin.castAdd s))
      (cell.bisect horizontal true) lam0 eta := by
  have hnocut : ∀ i,(orientationScalar horizontal*lam i).re≠cell.midpoint horizontal := by
    intro i hi
    have hh := hsep i
    simp only [shiftedEigenvalues,Complex.sub_re,Complex.ofReal_re,hi,sub_self,abs_zero] at hh
    linarith
  obtain ⟨W,mu,hmu,hdiag,hcond,hside⟩ := aligned_prefix_spectral_data r s (by omega) hr
    V lam hinj K hK hV horizontal (cell.midpoint horizontal) hnocut Z0 hZ0 hspace hzero
  have hraw' := aligned_raw_frame_error (by omega : 0 < r+s)
    (similarDiagonal V lam) Z Z0 raw hZ hZ0 q d hd hq hC hclose hraw
  let e : Fin r ↪ Fin (r+s) := ⟨Fin.castAdd s,by intro a b h; apply Fin.ext; exact congrArg (fun x : Fin (r+s) => x.val) h⟩
  have herr : spectralNorm (raw.submatrix (Fin.castAdd s) (Fin.castAdd s)-similarDiagonal W mu) ≤ d := by
    rw [← hdiag]
    exact (MatrixCompression.principal_submatrix_spectralNorm_le e
      (raw-Z0.conjTranspose*similarDiagonal V lam*Z0)).trans hraw'
  exact perturbed_child_spectralCellInvariant hr hrn lam lam0 labels cell horizontal true W mu
    _ K g eta d hK hg heta hd hcond hmu hgap hgap0 hmatch hcell
    (by intro i; simpa only [shiftedEigenvalues,Complex.sub_re,Complex.ofReal_re] using hsep i)
    (by simpa only [ite_true] using hside) herr hdb hegb

theorem aligned_suffix_cell (hs : 0 < s) (hsn : s ≤ n) :
    SpectralCellInvariant
      (raw.submatrix (Fin.natAdd r) (Fin.natAdd r))
      (cell.bisect horizontal false) lam0 eta := by
  have hnocut : ∀ i,(orientationScalar horizontal*lam i).re≠cell.midpoint horizontal := by
    intro i hi
    have hh := hsep i
    simp only [shiftedEigenvalues,Complex.sub_re,Complex.ofReal_re,hi,sub_self,abs_zero] at hh
    linarith
  obtain ⟨W,mu,hmu,hdiag,hcond,hside⟩ := aligned_suffix_spectral_data r s (by omega) hs
    V lam hinj K hK hV horizontal (cell.midpoint horizontal) hnocut Z0 hZ0 hspace hzero
  have hraw' := aligned_raw_frame_error (by omega : 0 < r+s)
    (similarDiagonal V lam) Z Z0 raw hZ hZ0 q d hd hq hC hclose hraw
  let e : Fin s ↪ Fin (r+s) := ⟨Fin.natAdd r,by intro a b h; apply Fin.ext; have hh := congrArg Fin.val h; dsimp at hh; omega⟩
  have herr : spectralNorm (raw.submatrix (Fin.natAdd r) (Fin.natAdd r)-similarDiagonal W mu) ≤ d := by
    rw [← hdiag]
    exact (MatrixCompression.principal_submatrix_spectralNorm_le e
      (raw-Z0.conjTranspose*similarDiagonal V lam*Z0)).trans hraw'
  exact perturbed_child_spectralCellInvariant hs hsn lam lam0 labels cell horizontal false W mu
    _ K g eta d hK hg heta hd hcond hmu hgap hgap0 hmatch hcell
    (by intro i; simpa only [shiftedEigenvalues,Complex.sub_re,Complex.ofReal_re] using hsep i)
    (by simpa only [Bool.false_eq_true,ite_false] using hside) herr hdb hegb
end

theorem trivial_child_cell {n m : ℕ} (hm : 0 < m) (hmn : m ≤ n)
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m→ℂ)
    (lam0 : Fin n→ℂ) (labels : Fin m→Fin n)
    (cell : Cell) (horizontal lower : Bool) (K g eta d q : ℝ)
    (Z raw : Matrix (Fin m) (Fin m) ℂ)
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
    (hclose : spectralNorm (1-Z) ≤ q)
    (hraw : spectralNorm (raw-Z.conjTranspose*similarDiagonal V lam*Z) ≤ 12*q)
    (hq : q ≤ d/128)
    (hrank : if lower then projectorRangeRank V (shiftedEigenvalues horizontal lam (cell.midpoint horizontal))=m
      else projectorRangeRank V (shiftedEigenvalues horizontal lam (cell.midpoint horizontal))=0)
    (hdb : d ≤ eta/(16*(n : ℝ)*K)) (hegb : eta ≤ g/(64*(n : ℝ))) :
    SpectralCellInvariant raw (cell.bisect horizontal lower) lam0 eta := by
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hcond : spectralNorm (V : Matrix (Fin m) (Fin m) ℂ)*
      spectralNorm ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ (m : ℝ)*K := by nlinarith
  have hclose' : spectralNorm (1-Z) ≤ 3*d/32 := by linarith
  have herr := aligned_raw_frame_error hm (similarDiagonal V lam) Z 1 raw hZ
    (Matrix.unitaryGroup (Fin m) ℂ).one_mem q d hd hq hC hclose' hraw
  simp only [Matrix.conjTranspose_one,one_mul,mul_one] at herr
  have hside : ∀ j,∃ i,lam j=lam i ∧
      if lower then (orientationScalar horizontal*lam i).re < cell.midpoint horizontal
      else cell.midpoint horizontal < (orientationScalar horizontal*lam i).re := by
    intro j
    refine ⟨j,rfl,?_⟩
    cases lower with
    | false =>
      simp only [Bool.false_eq_true,ite_false] at hrank ⊢
      have hh := rank_zero_all_positive V _ hrank j
      simpa only [shiftedEigenvalues,Complex.sub_re,Complex.ofReal_re,sub_pos] using hh
    | true =>
      simp only [ite_true] at hrank ⊢
      have hh := rank_full_all_nonpositive V _ hrank j
      have hs := hsep j
      rw [abs_of_nonpos hh] at hs
      simp only [shiftedEigenvalues,Complex.sub_re,Complex.ofReal_re] at hh hs
      linarith
  exact perturbed_child_spectralCellInvariant hm hmn lam lam0 labels cell horizontal lower V lam
    raw K g eta d hK hg heta hd hcond hinj hgap hgap0 hmatch hcell
    (by intro i; simpa only [shiftedEigenvalues,Complex.sub_re,Complex.ofReal_re] using hsep i)
    hside herr hdb hegb

end SchurFormal.SubdivisionValue
