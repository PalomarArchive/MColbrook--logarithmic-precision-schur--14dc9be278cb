module

public import Schur.GaussianEntryArrays

/-! A fixed spectral shift is nonsingular almost surely under the actual
independent complex Gaussian row law. -/

public section
open MeasureTheory ProbabilityTheory
open scoped NNReal
namespace SchurFormal.Gaussian
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def entryDeterminant (n : ℕ) :
    MvPolynomial (Fin n × Fin n) ℂ :=
  (Matrix.mvPolynomialX (Fin n) (Fin n) ℂ).det

theorem eval_entryDeterminant {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    MvPolynomial.eval (Function.uncurry M) (entryDeterminant n) = M.det := by
  exact Matrix.eval_det_mvPolynomialX (Fin n) ℂ (Function.uncurry M)

theorem entryDeterminant_ne_zero (n : ℕ) : entryDeterminant n ≠ 0 :=
  Matrix.det_mvPolynomialX_ne_zero (Fin n) ℂ

@[expose] noncomputable def flatEntryDeterminant (n : ℕ) :
    MvPolynomial (Fin (n * n)) ℂ :=
  MvPolynomial.rename finProdFinEquiv (entryDeterminant n)

theorem flatEntryDeterminant_ne_zero (n : ℕ) : flatEntryDeterminant n ≠ 0 := by
  intro hz
  apply entryDeterminant_ne_zero n
  apply (MvPolynomial.rename_injective
    (finProdFinEquiv : Fin n × Fin n ≃ Fin (n * n)) finProdFinEquiv.injective)
  simpa [flatEntryDeterminant] using hz

theorem affineGaussian_det_zero_null {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma : ℂ) (hsigma : sigma ≠ 0)
    (mean : ℂ) (v : ℝ≥0) (hv : v ≠ 0) :
    (Measure.pi (fun _ : Fin (n * n) => complexGaussian mean v))
      {x | (matrixFromEntryArray A sigma x).det = 0} = 0 := by
  let mu := complexGaussian mean v
  let : NullSingletonClass mu := ⟨fun z => complexGaussian_singleton mean z v hv⟩
  let a : Fin (n * n) → ℂ := fun k =>
    A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  have hnull := affine_mvPolynomial_zero_set_null mu a sigma hsigma
    (flatEntryDeterminant n) (flatEntryDeterminant_ne_zero n)
  have heval (x : Fin (n * n) → ℂ) :
      MvPolynomial.eval (fun k => a k + sigma * x k) (flatEntryDeterminant n) =
        (matrixFromEntryArray A sigma x).det := by
    unfold flatEntryDeterminant
    rw [MvPolynomial.eval_rename, ← eval_entryDeterminant]
    apply congrArg (fun values : Fin n × Fin n → ℂ =>
      MvPolynomial.eval values (entryDeterminant n))
    funext ij
    change A (finProdFinEquiv.symm (finProdFinEquiv ij)).1
      (finProdFinEquiv.symm (finProdFinEquiv ij)).2 + sigma * x (finProdFinEquiv ij) =
        A ij.1 ij.2 + sigma * x (finProdFinEquiv ij)
    rw [Equiv.symm_apply_apply]
  have heq :
      {x | MvPolynomial.eval (fun k => a k + sigma * x k) (flatEntryDeterminant n) = 0} =
      {x | (matrixFromEntryArray A sigma x).det = 0} := by
    ext x
    change (_ = 0) ↔ (_ = 0)
    rw [heval]
  rwa [heq] at hnull

theorem gaussianRows_det_zero_null {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma : ℝ) (hsigma : sigma ≠ 0) :
    (Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n))))
      {rows | (matrixFromRows A sigma rows).det = 0} = 0 := by
  have hsigmaC : (sigma : ℂ) ≠ 0 := by exact_mod_cast hsigma
  have hz := affineGaussian_det_zero_null A (sigma : ℂ) hsigmaC 0 2 (by norm_num)
  rw [complexGaussian_two_eq_stdGaussian, ← gaussianRows_entryArray_map n,
    MeasurableEquiv.map_apply] at hz
  have hpre : (rowEntryArrayEquiv n) ⁻¹'
      {x | (matrixFromEntryArray A (sigma : ℂ) x).det = 0} =
      {rows | (matrixFromRows A sigma rows).det = 0} := by
    ext rows
    have hm : matrixFromEntryArray A (sigma : ℂ) (rowEntryArrayEquiv n rows) =
        matrixFromRows A sigma rows := by
      ext i j
      change A i j + (sigma : ℂ) *
        (rows (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1).ofLp
          (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 =
        A i j + (sigma : ℂ) * (rows i).ofLp j
      rw [Equiv.symm_apply_apply]
    change ((matrixFromEntryArray A (sigma : ℂ) (rowEntryArrayEquiv n rows)).det = 0) ↔
      ((matrixFromRows A sigma rows).det = 0)
    rw [hm]
  rwa [hpre] at hz

theorem gaussianRows_shift_unit_ae {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma : ℝ) (hsigma : sigma ≠ 0) (z : ℂ) :
    ∀ᵐ rows ∂(Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n)))),
      IsUnit (matrixFromRows A sigma rows - z • (1 : Matrix (Fin n) (Fin n) ℂ)) := by
  have hz := gaussianRows_det_zero_null (A - z • 1) sigma hsigma
  have hm (rows : Fin n → EuclideanSpace ℂ (Fin n)) :
      matrixFromRows (A - z • 1) sigma rows = matrixFromRows A sigma rows - z • 1 := by
    ext i j
    simp [matrixFromRows]
    ring
  simp_rw [hm] at hz
  rw [ae_iff]
  have heq : {rows | ¬ IsUnit (matrixFromRows A sigma rows - z • (1 : Matrix (Fin n) (Fin n) ℂ))} =
      {rows | (matrixFromRows A sigma rows - z • (1 : Matrix (Fin n) (Fin n) ℂ)).det = 0} := by
    ext rows
    simp [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [heq]
  exact hz

#print axioms eval_entryDeterminant
#print axioms entryDeterminant_ne_zero
#print axioms flatEntryDeterminant_ne_zero
#print axioms affineGaussian_det_zero_null
#print axioms gaussianRows_det_zero_null
#print axioms gaussianRows_shift_unit_ae

end SchurFormal.Gaussian
