module
public import Schur.ChildLabelPropagation
public section
namespace SchurFormal.SubdivisionValue
open MatrixNewton SpectralHalfLabels ShiftedSign ComputedProjector ProjectorConditioning
set_option backward.isDefEq.respectTransparency false

theorem diagonal_function_independent {m : ℕ}
    (V W : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam mu : Fin m→ℂ)
    (hinj : Function.Injective lam)
    (hMatrix : similarDiagonal V lam=similarDiagonal W mu) (f : ℂ→ℂ) :
    similarDiagonal V (fun i => f (lam i))=similarDiagonal W (fun j => f (mu j)) := by
  let p := selectorPolynomial lam (fun i => f (lam i))
  have hpV : Polynomial.aeval (similarDiagonal V lam) p=similarDiagonal V (fun i => f (lam i)) :=
    aeval_selectorPolynomial V lam hinj _
  have hpW : Polynomial.aeval (similarDiagonal W mu) p=similarDiagonal W (fun j => f (mu j)) := by
    rw [aeval_similarDiagonal]
    congr 1
    funext j
    obtain ⟨i,hi⟩ := equal_diagonalizations_eigenvalue V W lam mu hMatrix j
    rw [hi]
    exact selectorPolynomial_eval lam hinj _ i
  calc
    _ = Polynomial.aeval (similarDiagonal V lam) p := hpV.symm
    _ = Polynomial.aeval (similarDiagonal W mu) p := by rw [hMatrix]
    _ = _ := hpW

theorem shifted_projector_independent {m : ℕ}
    (V W : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam mu : Fin m→ℂ)
    (hinj : Function.Injective lam)
    (hMatrix : similarDiagonal V lam=similarDiagonal W mu) (horizontal : Bool) (cut : ℝ) :
    negativeProjector V (shiftedEigenvalues horizontal lam cut)=
      negativeProjector W (shiftedEigenvalues horizontal mu cut) := by
  rw [shifted_negativeProjector,shifted_negativeProjector]
  exact diagonal_function_independent V W lam mu hinj hMatrix
    (fun z => if cut < (orientationScalar horizontal*z).re then 0 else 1)

@[expose] def HasSimpleDiagonalization {m : ℕ} (C : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∃ V : (Matrix (Fin m) (Fin m) ℂ)ˣ,∃ lam : Fin m→ℂ,
    C=similarDiagonal V lam ∧ Function.Injective lam

/-- A deterministic function of the finite history's stored block and cut.
It is used in probability events and is not an instruction of the algorithm. -/
@[expose] noncomputable def spectralCutProjector {m : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (horizontal : Bool) (cut : ℝ) :
    Matrix (Fin m) (Fin m) ℂ := by
  classical
  exact if h : HasSimpleDiagonalization C then
    negativeProjector (Classical.choose h)
      (shiftedEigenvalues horizontal (Classical.choose (Classical.choose_spec h)) cut)
    else 0

theorem spectralCutProjector_eq {m : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (horizontal : Bool) (cut : ℝ)
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m→ℂ)
    (hC : C=similarDiagonal V lam) (hinj : Function.Injective lam) :
    spectralCutProjector C horizontal cut=negativeProjector V (shiftedEigenvalues horizontal lam cut) := by
  classical
  have hex : HasSimpleDiagonalization C := ⟨V,lam,hC,hinj⟩
  rw [spectralCutProjector,dite_eq_left hex]
  obtain ⟨hdiag,hinj'⟩ := Classical.choose_spec (Classical.choose_spec hex)
  exact shifted_projector_independent _ _ _ _ hinj' (hdiag.symm.trans hC) horizontal cut

theorem spectralCutProjector_idempotent {m : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (horizontal : Bool) (cut : ℝ) :
    spectralCutProjector C horizontal cut*spectralCutProjector C horizontal cut=
      spectralCutProjector C horizontal cut := by
  classical
  by_cases hex : HasSimpleDiagonalization C
  · rw [spectralCutProjector,dite_eq_left hex]
    exact negativeProjector_idempotent _ _
  · simp [spectralCutProjector,hex]

theorem spectralCutProjector_norm_le {m : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (horizontal : Bool) (cut : ℝ)
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m→ℂ)
    (hC : C=similarDiagonal V lam) (hinj : Function.Injective lam) (K : ℝ)
    (hV : spectralNorm (V : Matrix (Fin m) (Fin m) ℂ)*
      spectralNorm ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ K) :
    spectralNorm (spectralCutProjector C horizontal cut) ≤ K := by
  rw [spectralCutProjector_eq C horizontal cut V lam hC hinj]
  exact negativeProjector_norm_le V _ K hV

theorem spectralCutProjector_comp {m : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (horizontal : Bool) (cut : ℝ) :
    let P := Matrix.toEuclideanCLM (n:=Fin m) (𝕜:=ℂ) (spectralCutProjector C horizontal cut)
    P.comp P=P := by
  have hh := congrArg (fun A : Matrix (Fin m) (Fin m) ℂ =>
    Matrix.toEuclideanCLM (n:=Fin m) (𝕜:=ℂ) A) (spectralCutProjector_idempotent C horizontal cut)
  rw [map_mul] at hh
  exact hh

theorem spectralCutProjector_rangeRank {m : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (horizontal : Bool) (cut : ℝ)
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m→ℂ)
    (hC : C=similarDiagonal V lam) (hinj : Function.Injective lam) :
    Module.finrank ℂ (Matrix.toEuclideanCLM (n:=Fin m) (𝕜:=ℂ)
      (spectralCutProjector C horizontal cut)).range=
      projectorRangeRank V (shiftedEigenvalues horizontal lam cut) := by
  rw [spectralCutProjector_eq C horizontal cut V lam hC hinj]
  rfl

theorem spectralCutProjector_rank_le {m : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (horizontal : Bool) (cut : ℝ) :
    Module.finrank ℂ (Matrix.toEuclideanCLM (n:=Fin m) (𝕜:=ℂ)
      (spectralCutProjector C horizontal cut)).range ≤ m := by
  have hh := Submodule.finrank_le
    (Matrix.toEuclideanCLM (n:=Fin m) (𝕜:=ℂ) (spectralCutProjector C horizontal cut)).range
  have hdim : Module.finrank ℂ (EuclideanSpace ℂ (Fin m))=m := by
    rw [(WithLp.linearEquiv 2 ℂ (Fin m→ℂ)).finrank_eq]
    simp
  simpa only [hdim] using hh

theorem spectralCutProjector_opNorm_le {m : ℕ}
    (C : Matrix (Fin m) (Fin m) ℂ) (horizontal : Bool) (cut : ℝ)
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m→ℂ)
    (hC : C=similarDiagonal V lam) (hinj : Function.Injective lam) (K : ℝ)
    (hV : spectralNorm (V : Matrix (Fin m) (Fin m) ℂ)*
      spectralNorm ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ K) :
    ‖Matrix.toEuclideanCLM (n:=Fin m) (𝕜:=ℂ) (spectralCutProjector C horizontal cut)‖ ≤ K := by
  rw [← spectralNorm_eq_opNorm]
  exact spectralCutProjector_norm_le C horizontal cut V lam hC hinj K hV

end SchurFormal.SubdivisionValue
