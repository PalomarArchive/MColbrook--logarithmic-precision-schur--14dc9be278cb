module

public import Schur.GaussianSimpleSpectrum
public import Schur.GaussianCoordinates

/-! Exact reassociation of scalar Gaussian entries into independent rows. -/

public section

open MeasureTheory ProbabilityTheory

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

theorem scalarPi_uncurry_map {ι κ : Type*} [Fintype ι] [Fintype κ]
    (mu : Measure ℂ) [IsProbabilityMeasure mu] :
    (Measure.pi (fun _ : ι => Measure.pi (fun _ : κ => mu))).map
      (MeasurableEquiv.curry ι κ ℂ).symm = Measure.pi (fun _ : ι × κ => mu) := by
  classical
  symm
  apply Measure.pi_eq
  intro s hs
  rw [MeasurableEquiv.map_apply]
  have hpre : (MeasurableEquiv.curry ι κ ℂ).symm ⁻¹' Set.univ.pi s =
      Set.univ.pi (fun i => Set.univ.pi (fun j => s (i, j))) := by
    ext x
    simp [MeasurableEquiv.coe_curry_symm, Set.mem_pi, Prod.forall]
  rw [hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun p : ι × κ => mu (s p))).symm

@[expose] def rowEntryArrayEquiv (n : ℕ) :
    (Fin n → EuclideanSpace ℂ (Fin n)) ≃ᵐ (Fin (n * n) → ℂ) where
  toFun := fun rows k => (rows (finProdFinEquiv.symm k).1).ofLp (finProdFinEquiv.symm k).2
  invFun := fun x i => WithLp.toLp 2 (fun j => x (finProdFinEquiv (i, j)))
  left_inv := by
    intro rows
    funext i
    apply WithLp.ofLp_injective
    funext j
    simp
  right_inv := by
    intro x
    funext k
    change x (finProdFinEquiv (finProdFinEquiv.symm k)) = x k
    rw [Equiv.apply_symm_apply]
  measurable_toFun := by
    change Measurable (fun rows : Fin n → EuclideanSpace ℂ (Fin n) =>
      fun k : Fin (n * n) => (rows (finProdFinEquiv.symm k).1).ofLp (finProdFinEquiv.symm k).2)
    fun_prop
  measurable_invFun := by
    change Measurable (fun x : Fin (n * n) → ℂ =>
      fun i : Fin n => WithLp.toLp 2 (fun j => x (finProdFinEquiv (i, j))))
    apply Measurable.of_eval
    intro i
    exact (MeasurableEquiv.toLp 2 (Fin n → ℂ)).measurable.comp (by fun_prop)

theorem gaussianRows_entryArray_map (n : ℕ) :
    (Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n)))).map
      (rowEntryArrayEquiv n) = Measure.pi (fun _ : Fin (n * n) => stdGaussian ℂ) := by
  let g : (Fin n → EuclideanSpace ℂ (Fin n)) → (Fin n → Fin n → ℂ) :=
    fun rows i => (rows i).ofLp
  let h : (Fin n → Fin n → ℂ) → (Fin n × Fin n → ℂ) := Function.uncurry
  let k : (Fin n × Fin n → ℂ) → (Fin (n * n) → ℂ) :=
    fun x t => x (finProdFinEquiv.symm t)
  have hg : Measurable g := by fun_prop
  have hh : Measurable h := measurable_uncurry
  have hk : Measurable k := by fun_prop
  have hoflp : Measurable (WithLp.ofLp : EuclideanSpace ℂ (Fin n) → (Fin n → ℂ)) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm.measurable
  have htolp : Measurable (WithLp.toLp 2 : (Fin n → ℂ) → EuclideanSpace ℂ (Fin n)) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℂ)).measurable
  have hcoord : (stdGaussian (EuclideanSpace ℂ (Fin n))).map WithLp.ofLp =
      Measure.pi (fun _ : Fin n => stdGaussian ℂ) := by
    rw [← stdGaussian_complex_pi, Measure.map_map hoflp htolp]
    exact Measure.map_id
  have h1 := Measure.pi_map_pi
    (μ := fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n)))
    (f := fun _ : Fin n => WithLp.ofLp)
    (fun _ => (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm.measurable.aemeasurable)
  simp only [hcoord] at h1
  have h2 := scalarPi_uncurry_map (ι := Fin n) (κ := Fin n) (stdGaussian ℂ)
  have h3 := Measure.pi_map_piCongrLeft
    (finProdFinEquiv : Fin n × Fin n ≃ Fin (n * n))
    (fun _ : Fin (n * n) => stdGaussian ℂ)
  change (Measure.pi (fun _ : Fin n => Measure.pi (fun _ : Fin n => stdGaussian ℂ))).map h =
    Measure.pi (fun _ : Fin n × Fin n => stdGaussian ℂ) at h2
  have hkEq : (MeasurableEquiv.piCongrLeft (fun _ : Fin (n * n) => ℂ)
      (finProdFinEquiv : Fin n × Fin n ≃ Fin (n * n)) :
        (Fin n × Fin n → ℂ) → (Fin (n * n) → ℂ)) = k := by
    funext x t
    simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft', k]
  rw [hkEq] at h3
  calc
    _ = (((Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n)))).map g).map h).map k := by
      rw [Measure.map_map hk hh, Measure.map_map (hk.comp hh) hg]
      rfl
    _ = _ := by rw [h1, h2, h3]

theorem gaussianRows_charpoly_separable_ae {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (sigma : ℝ) (hsigma : sigma ≠ 0) :
    (Measure.pi (fun _ : Fin n => stdGaussian (EuclideanSpace ℂ (Fin n))))
      {rows | ¬ (matrixFromRows A sigma rows).charpoly.Separable} = 0 := by
  have hsigmaC : (sigma : ℂ) ≠ 0 := by exact_mod_cast hsigma
  have hzero := affineGaussian_charpoly_separable_ae A (sigma : ℂ) hsigmaC 0 2 (by norm_num)
  rw [complexGaussian_two_eq_stdGaussian, ← gaussianRows_entryArray_map n,
    MeasurableEquiv.map_apply] at hzero
  have hpre : (rowEntryArrayEquiv n) ⁻¹'
      {x | ¬ (matrixFromEntryArray A (sigma : ℂ) x).charpoly.Separable} =
      {rows | ¬ (matrixFromRows A sigma rows).charpoly.Separable} := by
    ext rows
    have hm : matrixFromEntryArray A (sigma : ℂ) (rowEntryArrayEquiv n rows) =
        matrixFromRows A sigma rows := by
      ext i j
      change A i j + (sigma : ℂ) *
        (rows (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1).ofLp
          (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2 =
        A i j + (sigma : ℂ) * (rows i).ofLp j
      rw [Equiv.symm_apply_apply]
    change (¬ (matrixFromEntryArray A (sigma : ℂ) (rowEntryArrayEquiv n rows)).charpoly.Separable) ↔
      (¬ (matrixFromRows A sigma rows).charpoly.Separable)
    rw [hm]
  rw [hpre] at hzero
  exact hzero

#print axioms scalarPi_uncurry_map
#print axioms gaussianRows_entryArray_map
#print axioms gaussianRows_charpoly_separable_ae

end SchurFormal.Gaussian
