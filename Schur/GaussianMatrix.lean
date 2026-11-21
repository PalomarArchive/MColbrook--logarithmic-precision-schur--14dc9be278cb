module

public import Schur.GaussianScalar
public import Schur.SpectralNorm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Concrete row replacement and inverse-column fibres for Gaussian matrices.
No random-matrix event estimate is supplied as a hypothesis. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

@[expose] def replaceRow {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (j : Fin n) (row : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i k => if i = j then row k else B i k

@[expose] noncomputable def inverseColumn {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (B⁻¹ *ᵥ Pi.single j 1)

theorem replaceRow_mulVec {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (j : Fin n) (row q : Fin n → ℂ) :
    replaceRow B j row *ᵥ q = Function.update (B *ᵥ q) j (row ⬝ᵥ q) := by
  classical
  funext i
  by_cases hi : i = j
  · subst i
    simp [replaceRow, Matrix.mulVec, dotProduct]
  · simp [replaceRow, Matrix.mulVec, dotProduct, hi]

theorem exists_unit_other_row_kernel {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (hB : IsUnit B) (j : Fin n) :
    ∃ q : EuclideanSpace ℂ (Fin n), ‖q‖ = 1 ∧
      ∀ i, i ≠ j → (B *ᵥ q.ofLp) i = 0 := by
  classical
  let q0 := inverseColumn B j
  have hBq : B *ᵥ q0.ofLp = Pi.single j 1 := by
    change B *ᵥ (B⁻¹ *ᵥ Pi.single j 1) = _
    rw [Matrix.mulVec_mulVec, B.mul_nonsing_inv (B.isUnit_iff_isUnit_det.mp hB),
      Matrix.one_mulVec]
  have hq0 : q0 ≠ 0 := by
    intro hz
    have h := congrFun hBq j
    rw [hz] at h
    simp at h
  have hn : ‖q0‖ ≠ 0 := norm_ne_zero_iff.mpr hq0
  refine ⟨(‖q0‖⁻¹ : ℂ) • q0, ?_, ?_⟩
  · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hn]
  · intro i hi
    change (B *ᵥ ((‖q0‖⁻¹ : ℂ) • q0.ofLp)) i = 0
    rw [Matrix.mulVec_smul, hBq]
    simp [hi]

theorem inverseColumn_eq_zero_of_not_isUnit {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) (hB : ¬IsUnit B) :
    inverseColumn B j = 0 := by
  classical
  unfold inverseColumn
  rw [B.nonsing_inv_apply_not_isUnit (fun hd => hB (B.isUnit_iff_isUnit_det.mpr hd))]
  simp
  rfl

theorem replaceRow_mulVec_kernel {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (j : Fin n) (row : Fin n → ℂ) (q : EuclideanSpace ℂ (Fin n))
    (hq : ∀ i, i ≠ j → (B *ᵥ q.ofLp) i = 0) :
    replaceRow B j row *ᵥ q.ofLp = (row ⬝ᵥ q.ofLp) • Pi.single j 1 := by
  classical
  rw [replaceRow_mulVec]
  funext i
  by_cases hi : i = j
  · subst i
    simp
  · simp [hi, hq i hi]

theorem inverseColumn_norm_factor {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (hM : IsUnit M) (j : Fin n) (q : EuclideanSpace ℂ (Fin n)) (hq : ‖q‖ = 1)
    (alpha : ℂ) (hMq : M *ᵥ q.ofLp = alpha • Pi.single j 1) :
    ‖alpha‖ * ‖inverseColumn M j‖ = 1 := by
  classical
  have h := congrArg (fun v => M⁻¹ *ᵥ v) hMq
  rw [Matrix.mulVec_mulVec, M.nonsing_inv_mul (M.isUnit_iff_isUnit_det.mp hM),
    Matrix.one_mulVec, Matrix.mulVec_smul] at h
  have hh := congrArg (WithLp.toLp 2) h
  change q = alpha • inverseColumn M j at hh
  have hn := congrArg norm hh
  rw [hq, norm_smul] at hn
  exact hn.symm

@[expose] noncomputable def conjugateVector {n : ℕ} (q : EuclideanSpace ℂ (Fin n)) :
    EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (fun i => star (q.ofLp i))

theorem norm_conjugateVector {n : ℕ} (q : EuclideanSpace ℂ (Fin n)) :
    ‖conjugateVector q‖ = ‖q‖ := by
  rw [← euclideanNorm_ofLp, ← euclideanNorm_ofLp]
  simp [conjugateVector, euclideanNorm]

theorem dotProduct_eq_inner_conjugateVector {n : ℕ}
    (row : Fin n → ℂ) (q : EuclideanSpace ℂ (Fin n)) :
    row ⬝ᵥ q.ofLp = inner ℂ (conjugateVector q) (WithLp.toLp 2 row) := by
  simp [conjugateVector, dotProduct, PiLp.inner_apply, RCLike.inner_apply]

theorem inverseColumn_tail_implies_projection {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℂ) (j : Fin n)
    (q : EuclideanSpace ℂ (Fin n)) (hq : ‖q‖ = 1) (alpha : ℂ)
    (hMq : M *ᵥ q.ofLp = alpha • Pi.single j 1)
    (eps : ℝ) (heps : 0 < eps) (htail : 1 / eps < ‖inverseColumn M j‖) :
    ‖alpha‖ < eps := by
  have hM : IsUnit M := by
    by_contra hnot
    rw [inverseColumn_eq_zero_of_not_isUnit M j hnot, norm_zero] at htail
    exact (not_lt_of_ge (le_of_lt (one_div_pos.mpr heps))) htail
  have hfactor := inverseColumn_norm_factor M hM j q hq alpha hMq
  have hpos : 0 < ‖inverseColumn M j‖ := (one_div_pos.mpr heps).trans htail
  have hm : 1 < ‖inverseColumn M j‖ * eps := (div_lt_iff₀ heps).mp htail
  by_contra hnot
  have hmul := mul_le_mul_of_nonneg_right (le_of_not_gt hnot) hpos.le
  nlinarith

/-- A Gaussian row fibre has the sharp inverse-column tail when a nonsingular
completion is available. All other rows are deterministic in this theorem. -/
theorem rowReplacement_inverseColumn_tail_of_isUnit {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℂ) (hB : IsUnit B) (j : Fin n)
    (mean : EuclideanSpace ℂ (Fin n)) (sigma eps : ℝ)
    (hsigma : 0 < sigma) (heps : 0 < eps) :
    (stdGaussian (EuclideanSpace ℂ (Fin n)))
      {x | 1 / eps < ‖inverseColumn
        (replaceRow B j (mean + (sigma : ℂ) • x).ofLp) j‖} ≤
      ENNReal.ofReal (eps ^ 2 / (2 * sigma ^ 2)) := by
  obtain ⟨q, hq, hnull⟩ := exists_unit_other_row_kernel B hB j
  let u := conjugateVector q
  have hu : ‖u‖ = 1 := (norm_conjugateVector q).trans hq
  have hsub : {x | 1 / eps < ‖inverseColumn
      (replaceRow B j (mean + (sigma : ℂ) • x).ofLp) j‖} ⊆
      {x | ‖inner ℂ u mean + (sigma : ℂ) * inner ℂ u x‖ < eps} := by
    intro x hx
    let row := (mean + (sigma : ℂ) • x).ofLp
    have hMq := replaceRow_mulVec_kernel B j row q hnull
    have ha := inverseColumn_tail_implies_projection (replaceRow B j row) j q hq
      (row ⬝ᵥ q.ofLp) hMq eps heps hx
    have heq : row ⬝ᵥ q.ofLp = inner ℂ u mean + (sigma : ℂ) * inner ℂ u x := by
      rw [dotProduct_eq_inner_conjugateVector]
      change inner ℂ u (mean + (sigma : ℂ) • x) = _
      rw [inner_add_right, inner_smul_right]
    change ‖inner ℂ u mean + (sigma : ℂ) * inner ℂ u x‖ < eps
    simpa only [heq] using ha
  exact (measure_mono hsub).trans
    (stdGaussian_affine_inner_smallBall u hu (inner ℂ u mean) sigma hsigma eps heps.le)

theorem replaceRow_replaceRow {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (j : Fin n) (row₀ row₁ : Fin n → ℂ) :
    replaceRow (replaceRow B j row₀) j row₁ = replaceRow B j row₁ := by
  classical
  funext i k
  by_cases hi : i = j <;> simp [replaceRow, hi]

/-- Sharp Gaussian inverse-column tail on every row fibre, with no rank or
invertible-completion hypothesis. Singular matrices use the actual zero inverse. -/
theorem rowReplacement_inverseColumn_tail {n : ℕ}
    (B : Matrix (Fin n) (Fin n) ℂ) (j : Fin n)
    (mean : EuclideanSpace ℂ (Fin n)) (sigma eps : ℝ)
    (hsigma : 0 < sigma) (heps : 0 < eps) :
    (stdGaussian (EuclideanSpace ℂ (Fin n)))
      {x | 1 / eps < ‖inverseColumn
        (replaceRow B j (mean + (sigma : ℂ) • x).ofLp) j‖} ≤
      ENNReal.ofReal (eps ^ 2 / (2 * sigma ^ 2)) := by
  classical
  by_cases hcompletion : ∃ row, IsUnit (replaceRow B j row)
  · obtain ⟨row, hrow⟩ := hcompletion
    have h := rowReplacement_inverseColumn_tail_of_isUnit
      (replaceRow B j row) hrow j mean sigma eps hsigma heps
    simpa only [replaceRow_replaceRow] using h
  · have hempty : {x : EuclideanSpace ℂ (Fin n) | 1 / eps < ‖inverseColumn
        (replaceRow B j (mean + (sigma : ℂ) • x).ofLp) j‖} = ∅ := by
      ext x
      constructor
      · intro hx
        change 1 / eps < ‖inverseColumn
          (replaceRow B j (mean + (sigma : ℂ) • x).ofLp) j‖ at hx
        have hnot : ¬IsUnit (replaceRow B j (mean + (sigma : ℂ) • x).ofLp) :=
          fun hh => hcompletion ⟨_, hh⟩
        rw [inverseColumn_eq_zero_of_not_isUnit _ j hnot, norm_zero] at hx
        exact False.elim ((not_lt_of_ge (le_of_lt (one_div_pos.mpr heps))) hx)
      · intro hx
        exact False.elim hx
    rw [hempty, measure_empty]
    exact bot_le

theorem measurable_inverseColumn {n : ℕ} (j : Fin n) :
    Measurable (fun M : Matrix (Fin n) (Fin n) ℂ => inverseColumn M j) := by
  have hInv : Measurable (fun M : Matrix (Fin n) (Fin n) ℂ => M⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv]
    fun_prop
  have hvec : Measurable (fun M : Matrix (Fin n) (Fin n) ℂ => M⁻¹ *ᵥ Pi.single j 1) := by
    apply Measurable.of_eval
    intro i
    have hi : Measurable (fun M : Matrix (Fin n) (Fin n) ℂ => M⁻¹ i j) := hInv.eval.eval
    simpa only [Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col, Matrix.transpose_apply] using hi
  exact (MeasurableEquiv.toLp 2 (Fin n → ℂ)).measurable.comp hvec

theorem measurable_replaceRow {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (B : Ω → Matrix (Fin n) (Fin n) ℂ) (hB : Measurable B)
    (j : Fin n) (row : Ω → (Fin n → ℂ)) (hrow : Measurable row) :
    Measurable (fun omega => replaceRow (B omega) j (row omega)) := by
  classical
  unfold replaceRow
  fun_prop

/-- A measurable product event is bounded by a uniform bound on its actual fibres. -/
theorem probability_prod_event_le_of_fibres
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (mu : Measure Ω) [IsProbabilityMeasure mu] (nu : Measure X) [SFinite nu]
    (S : Set (Ω × X)) (hS : MeasurableSet S) (b : ℝ≥0∞)
    (hfibres : ∀ omega, nu {x | (omega, x) ∈ S} ≤ b) :
    mu.prod nu S ≤ b := by
  rw [Measure.prod_apply hS]
  calc
    _ ≤ ∫⁻ _ : Ω, b ∂mu := lintegral_mono hfibres
    _ = b := by simp

/-- Independent Gaussian-row averaging, with no rank assumption on the background. -/
theorem independentGaussianRow_inverseColumn_tail
    {Ω : Type*} [MeasurableSpace Ω] (mu : Measure Ω) [IsProbabilityMeasure mu]
    {n : ℕ} (B : Ω → Matrix (Fin n) (Fin n) ℂ) (hB : Measurable B)
    (j : Fin n) (mean : Ω → EuclideanSpace ℂ (Fin n)) (hmean : Measurable mean)
    (sigma eps : ℝ) (hsigma : 0 < sigma) (heps : 0 < eps) :
    (mu.prod (stdGaussian (EuclideanSpace ℂ (Fin n))))
      {p | 1 / eps < ‖inverseColumn
        (replaceRow (B p.1) j (mean p.1 + (sigma : ℂ) • p.2).ofLp) j‖} ≤
      ENNReal.ofReal (eps ^ 2 / (2 * sigma ^ 2)) := by
  have hrow : Measurable (fun p : Ω × EuclideanSpace ℂ (Fin n) =>
      (mean p.1 + (sigma : ℂ) • p.2).ofLp) := by fun_prop
  have hf := measurable_replaceRow (fun p : Ω × EuclideanSpace ℂ (Fin n) => B p.1)
    (hB.comp measurable_fst) j _ hrow
  have hS : MeasurableSet {p : Ω × EuclideanSpace ℂ (Fin n) | 1 / eps < ‖inverseColumn
      (replaceRow (B p.1) j (mean p.1 + (sigma : ℂ) • p.2).ofLp) j‖} := by
    exact measurableSet_Ioi.preimage (((measurable_inverseColumn j).comp hf).norm)
  apply probability_prod_event_le_of_fibres mu _ _ hS
  intro omega
  exact rowReplacement_inverseColumn_tail (B omega) j (mean omega) sigma eps hsigma heps

#print axioms replaceRow_mulVec
#print axioms exists_unit_other_row_kernel
#print axioms inverseColumn_eq_zero_of_not_isUnit
#print axioms replaceRow_mulVec_kernel
#print axioms inverseColumn_norm_factor
#print axioms norm_conjugateVector
#print axioms dotProduct_eq_inner_conjugateVector
#print axioms inverseColumn_tail_implies_projection
#print axioms rowReplacement_inverseColumn_tail_of_isUnit
#print axioms replaceRow_replaceRow
#print axioms rowReplacement_inverseColumn_tail
#print axioms measurable_inverseColumn
#print axioms measurable_replaceRow
#print axioms probability_prod_event_le_of_fibres
#print axioms independentGaussianRow_inverseColumn_tail

end SchurFormal.Gaussian
