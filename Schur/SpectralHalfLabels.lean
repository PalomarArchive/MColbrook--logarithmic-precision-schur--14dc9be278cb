module
public import Schur.FrameProjector
public import Schur.DiagonalBlockConditioning
public section
open Polynomial
open scoped Matrix
namespace SchurFormal.SpectralHalfLabels
set_option backward.isDefEq.respectTransparency false
open MatrixNewton ProjectorConditioning BlockCompression

@[expose] noncomputable def selectorPolynomial {n : ℕ} (lam : Fin n → ℂ)
    (f : Fin n → ℂ) : ℂ[X] :=
  ∑ i : Fin n, Polynomial.C (f i) * Lagrange.basis Finset.univ lam i

theorem selectorPolynomial_eval {n : ℕ} (lam : Fin n → ℂ)
    (hlam : Function.Injective lam) (f : Fin n → ℂ) (j : Fin n) :
    (selectorPolynomial lam f).eval (lam j) = f j := by
  classical
  simp [selectorPolynomial,Polynomial.eval_finsetSum,lagrange_eval_selector lam hlam ]

theorem aeval_selectorPolynomial {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ)
    (hlam : Function.Injective lam) (f : Fin n → ℂ) :
    aeval (similarDiagonal V lam) (selectorPolynomial lam f) = similarDiagonal V f := by
  rw [aeval_similarDiagonal]
  congr 1
  funext j
  exact selectorPolynomial_eval lam hlam f j

theorem unitary_similarity_pow {n : ℕ}
    (Z C : Matrix (Fin n) (Fin n) ℂ) (hZ : Z ∈ Matrix.unitaryGroup (Fin n) ℂ) (k : ℕ) :
    (Z.conjTranspose*C*Z)^k = Z.conjTranspose*C^k*Z := by
  have hZleft : Z.conjTranspose*Z=1 := hZ.1
  have hZright : Z*Z.conjTranspose=1 := hZ.2
  induction k with
  | zero => simpa only [pow_zero,Matrix.mul_one] using hZleft.symm
  | succ k ih =>
    rw [pow_succ,ih]
    calc
      _ = Z.conjTranspose*(C^k*(Z*Z.conjTranspose)*C)*Z := by simp only [mul_assoc]
      _ = _ := by rw [hZright]; simp only [mul_one,pow_succ,mul_assoc]

theorem unitary_similarity_aeval {n : ℕ}
    (Z C : Matrix (Fin n) (Fin n) ℂ) (hZ : Z ∈ Matrix.unitaryGroup (Fin n) ℂ) (p : ℂ[X]) :
    aeval (Z.conjTranspose*C*Z) p = Z.conjTranspose*(aeval C p)*Z := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,hp,hq,map_add,mul_add,add_mul]
  | monomial k c =>
    simp only [Polynomial.aeval_monomial]
    rw [unitary_similarity_pow Z C hZ]
    simp only [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul,mul_smul_comm]

theorem similarDiagonal_function_injective {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (f g : Fin n → ℂ)
    (h : similarDiagonal V f = similarDiagonal V g) : f=g := by
  have hinv : (↑(V⁻¹) : Matrix (Fin n) (Fin n) ℂ)*(V : Matrix (Fin n) (Fin n) ℂ)=1 := V.inv_mul
  have hdiag (f : Fin n → ℂ) :
      (↑(V⁻¹) : Matrix (Fin n) (Fin n) ℂ)*similarDiagonal V f*(V : Matrix (Fin n) (Fin n) ℂ) =
        Matrix.diagonal f := by
    calc
      _ = ((↑(V⁻¹) : Matrix (Fin n) (Fin n) ℂ)*↑V)*Matrix.diagonal f*
          ((↑(V⁻¹) : Matrix (Fin n) (Fin n) ℂ)*↑V) := by simp only [similarDiagonal,mul_assoc]
      _ = _ := by rw [hinv]; simp
  have ht := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ =>
    (↑(V⁻¹) : Matrix (Fin n) (Fin n) ℂ)*A*(V : Matrix (Fin n) (Fin n) ℂ)) h
  rw [hdiag,hdiag] at ht
  funext i
  have hi := congrArg (fun A : Matrix (Fin n) (Fin n) ℂ => A i i) ht
  simpa only [Matrix.diagonal_apply_eq] using hi

theorem aeval_scalar_eigenvalues {m : ℕ}
    (W : (Matrix (Fin m) (Fin m) ℂ)ˣ) (mu : Fin m → ℂ) (p : ℂ[X]) (c : ℂ)
    (h : aeval (similarDiagonal W mu) p = c • (1 : Matrix (Fin m) (Fin m) ℂ)) :
    ∀ j, p.eval (mu j) = c := by
  rw [aeval_similarDiagonal] at h
  have hc : c • (1 : Matrix (Fin m) (Fin m) ℂ) = similarDiagonal W (fun _=>c) := by
    rw [← similarDiagonal_one W,← similarDiagonal_smul]
    simp only [mul_one]
  rw [hc] at h
  exact congrFun (similarDiagonal_function_injective W _ _ h)

theorem compressed_selector_labels {n m : ℕ}
    (C P Z : Matrix (Fin n) (Fin n) ℂ)
    (hZ : Z ∈ Matrix.unitaryGroup (Fin n) ℂ) (p : ℂ[X]) (c : ℂ)
    (hpoly : aeval C p=P) (b : Fin n → ℕ) (a : ℕ)
    (e : {i : Fin n // b i=a} ≃ Fin m)
    (htri : (Z.conjTranspose*C*Z).BlockTriangular b)
    (hP : reindexedBlock b a e (Z.conjTranspose*P*Z) = c • (1 : Matrix (Fin m) (Fin m) ℂ))
    (W : (Matrix (Fin m) (Fin m) ℂ)ˣ) (mu : Fin m → ℂ)
    (hC : reindexedBlock b a e (Z.conjTranspose*C*Z)=similarDiagonal W mu) :
    ∀ j, p.eval (mu j)=c := by
  apply aeval_scalar_eigenvalues W mu p c
  rw [← hC,← reindexedBlock_aeval b a e _ htri p,
    unitary_similarity_aeval Z C hZ p,hpoly,hP]

theorem unitary_similarity_charpoly {n : ℕ}
    (Z C : Matrix (Fin n) (Fin n) ℂ) (hZ : Z ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (Z.conjTranspose*C*Z).charpoly = C.charpoly := by
  have hZright : Z*Z.conjTranspose=1 := hZ.2
  rw [mul_assoc,Matrix.charpoly_mul_comm]
  rw [mul_assoc,hZright,mul_one]


theorem unitary_similarity_diagonalizer {n : ℕ}
    (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : Z ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
    ∃ W : (Matrix (Fin n) (Fin n) ℂ)ˣ,
      (∀ f, similarDiagonal W f = Z.conjTranspose*similarDiagonal V f*Z) ∧
      spectralNorm (W : Matrix (Fin n) (Fin n) ℂ) *
        spectralNorm ((W : Matrix (Fin n) (Fin n) ℂ)⁻¹) =
      spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
        spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) := by
  have hZleft : Z.conjTranspose*Z=1 := hZ.1
  have hZright : Z*Z.conjTranspose=1 := hZ.2
  let U : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨Z,Z.conjTranspose,hZright,hZleft⟩
  let W := U⁻¹*V
  have hW : (W : Matrix (Fin n) (Fin n) ℂ) = Z.conjTranspose*(V : Matrix (Fin n) (Fin n) ℂ) := rfl
  have hWi : ((W : Matrix (Fin n) (Fin n) ℂ)⁻¹) =
      ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹)*Z := by
    rw [unit_matrix_inv,unit_matrix_inv]
    simp only [W,mul_inv_rev,Units.val_mul]
    rfl
  have hZstar : Z.conjTranspose ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    constructor
    · change Z.conjTranspose.conjTranspose*Z.conjTranspose=1
      rw [Matrix.conjTranspose_conjTranspose]
      exact hZright
    · change Z.conjTranspose*Z.conjTranspose.conjTranspose=1
      rw [Matrix.conjTranspose_conjTranspose]
      exact hZleft
  refine ⟨W,?_,?_⟩
  · intro f
    simp only [similarDiagonal,W,Units.val_mul,mul_inv_rev]
    change (Z.conjTranspose*(V : Matrix (Fin n) (Fin n) ℂ))*Matrix.diagonal f*
      (((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)*Z) =
      Z.conjTranspose*((V : Matrix (Fin n) (Fin n) ℂ)*Matrix.diagonal f*
        ((V⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ))*Z
    simp only [mul_assoc]
  · rw [hWi,hW,spectralNorm_unitary_mul _ _ hZstar,spectralNorm_mul_unitary _ _ hZ]

theorem unitary_block_eigenvalue_label {n m : ℕ} (hm : 0 < m)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ)
    (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : Z ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (b : Fin n → ℕ) (a : ℕ) (e : {i : Fin n // b i=a} ≃ Fin m)
    (htri : (Z.conjTranspose*similarDiagonal V lam*Z).BlockTriangular b)
    (W : (Matrix (Fin m) (Fin m) ℂ)ˣ) (mu : Fin m → ℂ)
    (hC : reindexedBlock b a e (Z.conjTranspose*similarDiagonal V lam*Z)=similarDiagonal W mu)
    (j : Fin m) : ∃ i, mu j=lam i := by
  have hz : mu j ∈ spectrum ℂ (reindexedBlock b a e (Z.conjTranspose*similarDiagonal V lam*Z)) := by
    rw [hC]
    exact EigenvectorConstruction.similarDiagonal_eigenvalue_mem_spectrum W mu j
  have hf := reindexedBlock_spectrum_subset b a e hm _ htri hz
  have hp := (Matrix.mem_spectrum_iff_isRoot_charpoly
    (A:=Z.conjTranspose*similarDiagonal V lam*Z)).mp hf
  change (Z.conjTranspose*similarDiagonal V lam*Z).charpoly.eval (mu j)=0 at hp
  rw [unitary_similarity_charpoly Z _ hZ,Gaussian.charpoly_similarDiagonal,Matrix.charpoly_diagonal] at hp
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C] at hp
  obtain ⟨i,hi,hzero⟩ := Finset.prod_eq_zero_iff.mp hp
  exact ⟨i,sub_eq_zero.mp hzero⟩

theorem selector_child_labels {n m : ℕ} (hm : 0 < m)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (hlam : Function.Injective lam)
    (f : Fin n → ℂ) (Z : Matrix (Fin n) (Fin n) ℂ)
    (hZ : Z ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (b : Fin n → ℕ) (a : ℕ) (e : {i : Fin n // b i=a} ≃ Fin m)
    (htri : (Z.conjTranspose*similarDiagonal V lam*Z).BlockTriangular b)
    (c : ℂ) (hP : reindexedBlock b a e (Z.conjTranspose*similarDiagonal V f*Z) =
      c • (1 : Matrix (Fin m) (Fin m) ℂ))
    (W : (Matrix (Fin m) (Fin m) ℂ)ˣ) (mu : Fin m → ℂ)
    (hC : reindexedBlock b a e (Z.conjTranspose*similarDiagonal V lam*Z)=similarDiagonal W mu) :
    ∀ j, ∃ i, mu j=lam i ∧ f i=c := by
  have hp := compressed_selector_labels (similarDiagonal V lam) (similarDiagonal V f)
    Z hZ (selectorPolynomial lam f) c (aeval_selectorPolynomial V lam hlam f) b a e htri hP W mu hC
  intro j
  obtain ⟨i,hi⟩ := unitary_block_eigenvalue_label hm V lam Z hZ b a e htri W mu hC j
  refine ⟨i,hi,?_⟩
  have h := hp j
  rw [hi,selectorPolynomial_eval lam hlam f i] at h
  exact h



@[expose] noncomputable def halfSelector {n : ℕ} (lam : Fin n → ℂ) (rotation : ℂ) (cut : ℝ) :
    Fin n → ℂ := fun i => if cut < (rotation*lam i).re then 0 else 1

theorem halfSelector_idempotent {n : ℕ}
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (rotation : ℂ) (cut : ℝ) :
    similarDiagonal V (halfSelector lam rotation cut) *
      similarDiagonal V (halfSelector lam rotation cut) =
      similarDiagonal V (halfSelector lam rotation cut) := by
  rw [similarDiagonal_mul]
  congr 1
  funext i
  unfold halfSelector
  split_ifs <;> simp

/-- Both the child's eigenbasis and its labels are derived from the actual
full comparison frame and its spectral projector. -/
theorem split_child_conditioning_and_half {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (hlam : Function.Injective lam)
    (K : ℝ) (hK : 1 ≤ K)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ K)
    (rotation : ℂ) (cut : ℝ) (hnocut : ∀ i, (rotation*lam i).re ≠ cut)
    (Z : Matrix (Fin n) (Fin n) ℂ) (hZ : Z ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (keep : Fin n → Bool)
    (hspace : RangeAlignment.selectedFrameSpace Z keep =
      (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℂ)
        (similarDiagonal V (halfSelector lam rotation cut))).range)
    (b : Fin n → ℕ) (a : ℕ) (e : {i : Fin n // b i=a} ≃ Fin m)
    (htri : (Z.conjTranspose*similarDiagonal V lam*Z).BlockTriangular b)
    (selected : Bool) (hidx : ∀ i : Fin m, keep (blockIndexEmbedding e i)=selected) :
    ∃ (W : (Matrix (Fin m) (Fin m) ℂ)ˣ) (mu : Fin m → ℂ),
      Function.Injective mu ∧
      reindexedBlock b a e (Z.conjTranspose*similarDiagonal V lam*Z)=similarDiagonal W mu ∧
      spectralNorm (W : Matrix (Fin m) (Fin m) ℂ) *
        spectralNorm ((W : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ (m : ℝ)*K ∧
      (∀ j, ∃ i, mu j=lam i ∧
        if selected then (rotation*lam i).re < cut else cut < (rotation*lam i).re) := by
  obtain ⟨V0,hfamily,hcond⟩ := unitary_similarity_diagonalizer Z hZ V
  have hfull := (hfamily lam).symm
  have htri0 : (similarDiagonal V0 lam).BlockTriangular b := by rw [← hfull]; exact htri
  obtain ⟨W,mu,hmu,hC,hW⟩ := diagonal_block_conditioning hn hm V0 lam hlam K hK
    (by rw [hcond]; exact hV) b a e htri0
  have hC0 : reindexedBlock b a e (Z.conjTranspose*similarDiagonal V lam*Z)=similarDiagonal W mu := by
    rw [hfull]
    exact hC
  have hP : reindexedBlock b a e
      (Z.conjTranspose*similarDiagonal V (halfSelector lam rotation cut)*Z) =
      (if selected then (1 : ℂ) else 0) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    change (Z.conjTranspose*similarDiagonal V (halfSelector lam rotation cut)*Z).submatrix
      (blockIndexEmbedding e) (blockIndexEmbedding e) = _
    cases selected with
    | false =>
      have hz := RangeAlignment.frame_projector_unselected_block
        (similarDiagonal V (halfSelector lam rotation cut)) Z hZ keep hspace
        (blockIndexEmbedding e) (fun i => by rw [hidx i]; decide)
      simpa only [Bool.false_eq_true,ite_false,zero_smul] using hz
    | true =>
      have hz := RangeAlignment.frame_projector_selected_block
        (similarDiagonal V (halfSelector lam rotation cut)) Z
        (halfSelector_idempotent V lam rotation cut) hZ keep hspace
        (blockIndexEmbedding e) hidx
      simpa only [ite_true,one_smul] using hz
  have hlabels := selector_child_labels hm V lam hlam (halfSelector lam rotation cut)
    Z hZ b a e htri (if selected then (1 : ℂ) else 0) hP W mu hC0
  refine ⟨W,mu,hmu,hC0,hW,?_⟩
  intro j
  obtain ⟨i,hi,hf⟩ := hlabels j
  refine ⟨i,hi,?_⟩
  cases selected with
  | false =>
    simp only [Bool.false_eq_true,ite_false] at hf ⊢
    by_contra h
    change (if cut < (rotation*lam i).re then (0 : ℂ) else 1) = 0 at hf
    rw [if_neg h] at hf
    norm_num at hf
  | true =>
    simp only [ite_true] at hf ⊢
    have hle : (rotation*lam i).re ≤ cut := by
      by_contra h
      have hp : cut < (rotation*lam i).re := by linarith
      change (if cut < (rotation*lam i).re then (0 : ℂ) else 1) = 1 at hf
      rw [if_pos hp] at hf
      norm_num at hf
    have hne := hnocut i
    exact lt_of_le_of_ne hle hne

end SchurFormal.SpectralHalfLabels
