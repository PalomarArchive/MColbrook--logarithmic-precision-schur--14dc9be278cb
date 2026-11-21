module

public import Schur.GaussianMatrix

/-! An actual iid Gaussian row law and its product-coordinate decomposition. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix Matrix.Norms.L2Operator

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

@[expose] def rowIndexEquiv {n : ℕ} (j : Fin n) :
    Option {i : Fin n // i ≠ j} ≃ Fin n where
  toFun := fun v => match v with | none => j | some i => i.val
  invFun := fun i => if hi : i = j then none else some ⟨i, hi⟩
  left_inv := by
    intro v
    cases v with
    | none => simp
    | some i => simp [i.property]
  right_inv := by
    intro i
    by_cases hi : i = j <;> simp [hi]

@[expose] def assembleRows {m n : ℕ} (j : Fin m)
    (p : ({i : Fin m // i ≠ j} → EuclideanSpace ℂ (Fin n)) × EuclideanSpace ℂ (Fin n)) :
    Fin m → EuclideanSpace ℂ (Fin n) :=
  fun i => if hi : i = j then p.2 else p.1 ⟨i, hi⟩

theorem assembleRows_apply {m n : ℕ} (j : Fin m)
    (p : ({i : Fin m // i ≠ j} → EuclideanSpace ℂ (Fin n)) × EuclideanSpace ℂ (Fin n))
    (i : Fin m) : assembleRows j p i = if hi : i = j then p.2 else p.1 ⟨i, hi⟩ := rfl

theorem measurable_assembleRows {m n : ℕ} (j : Fin m) :
    Measurable (assembleRows (n := n) j) := by
  unfold assembleRows
  fun_prop

@[expose] def assembleRowsEquiv {m n : ℕ} (j : Fin m) :
    (({i : Fin m // i ≠ j} → EuclideanSpace ℂ (Fin n)) × EuclideanSpace ℂ (Fin n)) ≃ᵐ
      (Fin m → EuclideanSpace ℂ (Fin n)) where
  toFun := assembleRows j
  invFun := fun rows => (fun i => rows i.val, rows j)
  left_inv := by
    intro p
    apply Prod.ext
    · funext i
      simp [assembleRows, i.property]
    · simp [assembleRows]
  right_inv := by
    intro rows
    funext i
    by_cases hi : i = j <;> simp [assembleRows, hi]
  measurable_toFun := measurable_assembleRows j
  measurable_invFun := by
    change Measurable (fun rows : Fin m → EuclideanSpace ℂ (Fin n) =>
      ((fun i : {i : Fin m // i ≠ j} => rows i.val), rows j))
    fun_prop

theorem gaussianRows_assemble_map {m n : ℕ} (j : Fin m) :
    Measure.map (assembleRows (n := n) j)
      ((Measure.pi fun _ : {i : Fin m // i ≠ j} =>
        stdGaussian (EuclideanSpace ℂ (Fin n))).prod (stdGaussian (EuclideanSpace ℂ (Fin n)))) =
      Measure.pi (fun _ : Fin m => stdGaussian (EuclideanSpace ℂ (Fin n))) := by
  classical
  symm
  apply Measure.pi_eq
  intro s hs
  change (Measure.map (assembleRowsEquiv (n := n) j)
    ((Measure.pi fun _ : {i : Fin m // i ≠ j} => stdGaussian (EuclideanSpace ℂ (Fin n))).prod
      (stdGaussian (EuclideanSpace ℂ (Fin n))))) (Set.univ.pi s) = _
  rw [MeasurableEquiv.map_apply]
  have hpre : assembleRows (n := n) j ⁻¹' Set.univ.pi s =
      (Set.univ.pi (fun i : {i : Fin m // i ≠ j} => s i.val)) ×ˢ s j := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro i
        simpa [assembleRows, i.property] using h i.val
      · simpa [assembleRows] using h j
    · rintro ⟨hother, hj⟩ i
      by_cases hi : i = j
      · subst i
        simpa [assembleRows] using hj
      · simpa [assembleRows, hi] using hother ⟨i, hi⟩
  change ((Measure.pi fun _ : {i : Fin m // i ≠ j} =>
      stdGaussian (EuclideanSpace ℂ (Fin n))).prod (stdGaussian (EuclideanSpace ℂ (Fin n))))
      ((assembleRows (n := n) j) ⁻¹' Set.univ.pi s) = _
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hprod := Fintype.prod_equiv (rowIndexEquiv j)
    (fun i => (stdGaussian (EuclideanSpace ℂ (Fin n))) (s ((rowIndexEquiv j) i)))
    (fun i => (stdGaussian (EuclideanSpace ℂ (Fin n))) (s i)) (fun _ => rfl)
  simpa [rowIndexEquiv, mul_comm] using hprod

/-- Actual iid Gaussian product events can be bounded on fixed-coordinate fibres. -/
theorem gaussianProduct_event_le_of_fibres {m n : ℕ} (j : Fin m)
    (S : Set (Fin m → EuclideanSpace ℂ (Fin n))) (hS : MeasurableSet S) (b : ℝ≥0∞)
    (hfibres : ∀ other : {i : Fin m // i ≠ j} → EuclideanSpace ℂ (Fin n),
      stdGaussian (EuclideanSpace ℂ (Fin n)) {x | assembleRows j (other, x) ∈ S} ≤ b) :
    (Measure.pi (fun _ : Fin m => stdGaussian (EuclideanSpace ℂ (Fin n)))) S ≤ b := by
  classical
  rw [← gaussianRows_assemble_map j, Measure.map_apply (measurable_assembleRows j) hS]
  exact probability_prod_event_le_of_fibres
    (Measure.pi (fun _ : {i : Fin m // i ≠ j} => stdGaussian (EuclideanSpace ℂ (Fin n))))
    (stdGaussian (EuclideanSpace ℂ (Fin n))) _ (hS.preimage (measurable_assembleRows j)) b hfibres

@[expose] noncomputable def matrixFromRows {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma : ℝ)
    (rows : Fin n → EuclideanSpace ℂ (Fin n)) : Matrix (Fin n) (Fin n) ℂ :=
  fun i k => A i k + (sigma : ℂ) * (rows i).ofLp k

@[expose] noncomputable def matrixFromOtherRows {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma : ℝ) (j : Fin n)
    (rows : {i : Fin n // i ≠ j} → EuclideanSpace ℂ (Fin n)) :
    Matrix (Fin n) (Fin n) ℂ :=
  matrixFromRows A sigma (fun i => if hi : i = j then 0 else rows ⟨i, hi⟩)

theorem measurable_matrixFromRows {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma : ℝ) : Measurable (matrixFromRows A sigma) := by
  unfold matrixFromRows
  fun_prop

theorem measurable_matrixFromOtherRows {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma : ℝ) (j : Fin n) :
    Measurable (matrixFromOtherRows A sigma j) := by
  unfold matrixFromOtherRows matrixFromRows
  fun_prop

theorem matrixFromRows_assemble {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma : ℝ) (j : Fin n)
    (p : ({i : Fin n // i ≠ j} → EuclideanSpace ℂ (Fin n)) × EuclideanSpace ℂ (Fin n)) :
    matrixFromRows A sigma (assembleRows j p) =
      replaceRow (matrixFromOtherRows A sigma j p.1) j
        ((WithLp.toLp 2 (fun k => A j k)) + (sigma : ℂ) • p.2).ofLp := by
  classical
  funext i k
  by_cases hi : i = j
  · subst i
    simp [matrixFromRows, assembleRows_apply, replaceRow]
  · simp [matrixFromRows, matrixFromOtherRows, assembleRows_apply, replaceRow, hi]

/-- Sharp inverse-column probability for an actual iid Gaussian row matrix.
The scalar variance is the real-coordinate convention of Mathlib's standard law. -/
theorem gaussianRows_inverseColumn_tail {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) (sigma eps : ℝ)
    (hsigma : 0 < sigma) (heps : 0 < eps) :
    (Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n))))
      {rows | 1 / eps < ‖inverseColumn (matrixFromRows A sigma rows) j‖} ≤
      ENNReal.ofReal (eps ^ 2 / (2 * sigma ^ 2)) := by
  classical
  let S : Set (Fin n → EuclideanSpace ℂ (Fin n)) :=
    {rows | 1 / eps < ‖inverseColumn (matrixFromRows A sigma rows) j‖}
  have hS : MeasurableSet S :=
    measurableSet_Ioi.preimage (((measurable_inverseColumn j).comp
      (measurable_matrixFromRows A sigma)).norm)
  change (Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n)))) S ≤ _
  rw [← gaussianRows_assemble_map j, Measure.map_apply (measurable_assembleRows j) hS]
  have h := independentGaussianRow_inverseColumn_tail
    (Measure.pi (fun _ : {i : Fin n // i ≠ j} => stdGaussian (EuclideanSpace ℂ (Fin n))))
    (matrixFromOtherRows A sigma j) (measurable_matrixFromOtherRows A sigma j) j
    (fun _ => WithLp.toLp 2 (fun k => A j k)) measurable_const sigma eps hsigma heps
  have hEq : (assembleRows j) ⁻¹' S =
      {p | 1 / eps < ‖inverseColumn
        (replaceRow (matrixFromOtherRows A sigma j p.1) j
          ((WithLp.toLp 2 (fun k => A j k)) + (sigma : ℂ) • p.2).ofLp) j‖} := by
    ext p
    change (1 / eps < ‖inverseColumn (matrixFromRows A sigma (assembleRows j p)) j‖) ↔
      (1 / eps < ‖inverseColumn
        (replaceRow (matrixFromOtherRows A sigma j p.1) j
          ((WithLp.toLp 2 (fun k => A j k)) + (sigma : ℂ) • p.2).ofLp) j‖)
    rw [matrixFromRows_assemble]
  rw [hEq]
  exact h

/-- The exact normalized-noise constant needed for the conditioning argument. -/
theorem normalizedGaussianRows_inverseColumn_tail {n : ℕ} (hn : 0 < n)
    (A : Matrix (Fin n) (Fin n) ℂ) (j : Fin n) (gamma eps : ℝ)
    (hgamma : 0 < gamma) (heps : 0 < eps) :
    (Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n))))
      {rows | 1 / eps < ‖inverseColumn
        (matrixFromRows A (gamma / Real.sqrt (2 * (n : ℝ))) rows) j‖} ≤
      ENNReal.ofReal ((n : ℝ) * eps ^ 2 / gamma ^ 2) := by
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsqrt : 0 < Real.sqrt (2 * (n : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have h := gaussianRows_inverseColumn_tail A j (gamma / Real.sqrt (2 * (n : ℝ))) eps
    (div_pos hgamma hsqrt) heps
  have halgebra : eps ^ 2 / (2 * (gamma / Real.sqrt (2 * (n : ℝ))) ^ 2) =
      (n : ℝ) * eps ^ 2 / gamma ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * (n : ℝ))]
    field_simp
  simpa only [halgebra] using h

#print axioms assembleRows_apply
#print axioms measurable_assembleRows
#print axioms gaussianRows_assemble_map
#print axioms gaussianProduct_event_le_of_fibres
#print axioms measurable_matrixFromRows
#print axioms measurable_matrixFromOtherRows
#print axioms matrixFromRows_assemble
#print axioms gaussianRows_inverseColumn_tail
#print axioms normalizedGaussianRows_inverseColumn_tail

end SchurFormal.Gaussian
