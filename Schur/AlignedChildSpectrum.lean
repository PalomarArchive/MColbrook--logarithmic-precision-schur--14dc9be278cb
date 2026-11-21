module
public import Schur.PrefixBlockStructure
public import Schur.ShiftedSign
public section
namespace SchurFormal.SubdivisionValue
open MatrixNewton SpectralHalfLabels ShiftedSign
set_option backward.isDefEq.respectTransparency false

theorem aligned_prefix_spectral_data (r s : ℕ) (hm : 0 < r+s) (hchild : 0 < r)
    (V : (Matrix (Fin (r+s)) (Fin (r+s)) ℂ)ˣ) (lam : Fin (r+s)→ℂ)
    (hinj : Function.Injective lam) (K : ℝ) (hK : 1 ≤ K)
    (hV : spectralNorm (V : Matrix (Fin (r+s)) (Fin (r+s)) ℂ)*
      spectralNorm ((V : Matrix (Fin (r+s)) (Fin (r+s)) ℂ)⁻¹) ≤ K)
    (horizontal : Bool) (cut : ℝ)
    (hnocut : ∀ i,(orientationScalar horizontal*lam i).re ≠ cut)
    (Z0 : Matrix (Fin (r+s)) (Fin (r+s)) ℂ)
    (hZ0 : Z0 ∈ Matrix.unitaryGroup (Fin (r+s)) ℂ)
    (hspace : RangeAlignment.selectedFrameSpace Z0 (fun i => decide (i.val < r))=
      (Matrix.toEuclideanCLM (n:=Fin (r+s)) (𝕜:=ℂ)
        (ComputedProjector.negativeProjector V (shiftedEigenvalues horizontal lam cut))).range)
    (hzero : RangeAlignment.lowerLeftMask (fun i => decide (i.val < r))
      (Z0.conjTranspose*similarDiagonal V lam*Z0)=0) :
    ∃ (W : (Matrix (Fin r) (Fin r) ℂ)ˣ) (mu : Fin r→ℂ),
      Function.Injective mu ∧
      (Z0.conjTranspose*similarDiagonal V lam*Z0).submatrix (Fin.castAdd s) (Fin.castAdd s)=
        similarDiagonal W mu ∧
      spectralNorm (W : Matrix (Fin r) (Fin r) ℂ)*
        spectralNorm ((W : Matrix (Fin r) (Fin r) ℂ)⁻¹) ≤ (r : ℝ)*K ∧
      (∀ j,∃ i,mu j=lam i ∧ (orientationScalar horizontal*lam i).re < cut) := by
  have hspace' : RangeAlignment.selectedFrameSpace Z0 (fun i => decide (i.val < r))=
      (Matrix.toEuclideanCLM (n:=Fin (r+s)) (𝕜:=ℂ)
        (similarDiagonal V (halfSelector lam (orientationScalar horizontal) cut))).range := by
    rw [← shifted_negativeProjector]
    exact hspace
  have hh := split_child_conditioning_and_half hm hchild V lam hinj K hK hV
    (orientationScalar horizontal) cut hnocut Z0 hZ0 (fun i => decide (i.val < r)) hspace'
    (prefixBlockIndex r s) 0 (prefixFiberEquiv r s)
    (lowerLeftMask_blockTriangular r s _ hzero) true (prefixFiber_selected r s)
  simpa only [prefix_reindexedBlock,Bool.false_eq_true,ite_false,ite_true] using hh

theorem aligned_suffix_spectral_data (r s : ℕ) (hm : 0 < r+s) (hchild : 0 < s)
    (V : (Matrix (Fin (r+s)) (Fin (r+s)) ℂ)ˣ) (lam : Fin (r+s)→ℂ)
    (hinj : Function.Injective lam) (K : ℝ) (hK : 1 ≤ K)
    (hV : spectralNorm (V : Matrix (Fin (r+s)) (Fin (r+s)) ℂ)*
      spectralNorm ((V : Matrix (Fin (r+s)) (Fin (r+s)) ℂ)⁻¹) ≤ K)
    (horizontal : Bool) (cut : ℝ)
    (hnocut : ∀ i,(orientationScalar horizontal*lam i).re ≠ cut)
    (Z0 : Matrix (Fin (r+s)) (Fin (r+s)) ℂ)
    (hZ0 : Z0 ∈ Matrix.unitaryGroup (Fin (r+s)) ℂ)
    (hspace : RangeAlignment.selectedFrameSpace Z0 (fun i => decide (i.val < r))=
      (Matrix.toEuclideanCLM (n:=Fin (r+s)) (𝕜:=ℂ)
        (ComputedProjector.negativeProjector V (shiftedEigenvalues horizontal lam cut))).range)
    (hzero : RangeAlignment.lowerLeftMask (fun i => decide (i.val < r))
      (Z0.conjTranspose*similarDiagonal V lam*Z0)=0) :
    ∃ (W : (Matrix (Fin s) (Fin s) ℂ)ˣ) (mu : Fin s→ℂ),
      Function.Injective mu ∧
      (Z0.conjTranspose*similarDiagonal V lam*Z0).submatrix (Fin.natAdd r) (Fin.natAdd r)=
        similarDiagonal W mu ∧
      spectralNorm (W : Matrix (Fin s) (Fin s) ℂ)*
        spectralNorm ((W : Matrix (Fin s) (Fin s) ℂ)⁻¹) ≤ (s : ℝ)*K ∧
      (∀ j,∃ i,mu j=lam i ∧ cut < (orientationScalar horizontal*lam i).re) := by
  have hspace' : RangeAlignment.selectedFrameSpace Z0 (fun i => decide (i.val < r))=
      (Matrix.toEuclideanCLM (n:=Fin (r+s)) (𝕜:=ℂ)
        (similarDiagonal V (halfSelector lam (orientationScalar horizontal) cut))).range := by
    rw [← shifted_negativeProjector]
    exact hspace
  have hh := split_child_conditioning_and_half hm hchild V lam hinj K hK hV
    (orientationScalar horizontal) cut hnocut Z0 hZ0 (fun i => decide (i.val < r)) hspace'
    (prefixBlockIndex r s) 1 (suffixFiberEquiv r s)
    (lowerLeftMask_blockTriangular r s _ hzero) false (suffixFiber_unselected r s)
  simpa only [suffix_reindexedBlock,Bool.false_eq_true,ite_false,ite_true] using hh

end SchurFormal.SubdivisionValue
