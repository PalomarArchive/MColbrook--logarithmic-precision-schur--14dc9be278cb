module
public import Schur.GaussianCouplingRows
public import Schur.GaussianRange

/-! Row-major rectangular packets are reassociated into actual independent
proper Gaussian columns, with the sharp oblique-projector range tail. -/

public section
namespace SchurFormal.Gaussian
open MeasureTheory ProbabilityTheory SchurFormal.Quantization
open scoped ENNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def columnEntryArrayEquiv (m r : ℕ) :
    (Fin r → EuclideanSpace ℂ (Fin m)) ≃ᵐ (Fin (m * r) → ℂ) where
  toFun := fun cols k => (cols (finProdFinEquiv.symm k).2).ofLp (finProdFinEquiv.symm k).1
  invFun := fun entries j => WithLp.toLp 2 (fun i => entries (finProdFinEquiv (i, j)))
  left_inv := by
    intro cols
    funext j
    apply WithLp.ofLp_injective
    funext i
    simp
  right_inv := by
    intro entries
    funext k
    exact congrArg entries (Equiv.apply_symm_apply finProdFinEquiv k)
  measurable_toFun := by
    change Measurable (fun cols : Fin r → EuclideanSpace ℂ (Fin m) =>
      fun k : Fin (m * r) => (cols (finProdFinEquiv.symm k).2).ofLp (finProdFinEquiv.symm k).1)
    fun_prop
  measurable_invFun := by
    change Measurable (fun entries : Fin (m * r) → ℂ =>
      fun j : Fin r => WithLp.toLp 2 (fun i => entries (finProdFinEquiv (i, j))))
    apply Measurable.of_eval
    intro j
    exact (MeasurableEquiv.toLp 2 (Fin m → ℂ)).measurable.comp (by fun_prop)

theorem properColumns_entryArray_map (m r : ℕ) :
    (Measure.pi (fun _ : Fin r => properVectorGaussian m)).map (columnEntryArrayEquiv m r) =
      Measure.pi (fun _ : Fin (m * r) => complexGaussian 0 1) := by
  let e0 : Fin r × Fin m ≃ Fin (m * r) :=
    (Equiv.prodComm (Fin r) (Fin m)).trans finProdFinEquiv
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (m * r) => ℂ) e0
  have heq : (columnEntryArrayEquiv m r : _ → _) = e ∘ rowScalarEquiv r m := by
    funext cols k
    simp [columnEntryArrayEquiv, e, e0, rowScalarEquiv, MeasurableEquiv.piCongrLeft,
      Equiv.piCongrLeft, Equiv.piCongrLeft']
  rw [heq, ← Measure.map_map e.measurable (rowScalarEquiv r m).measurable,
    properRows_scalar_law]
  exact Measure.pi_map_piCongrLeft e0 (fun _ : Fin (m * r) => complexGaussian 0 1)

theorem properColumns_entryArray_inverse_map (m r : ℕ) :
    (Measure.pi (fun _ : Fin (m * r) => complexGaussian 0 1)).map
      (columnEntryArrayEquiv m r).symm =
      Measure.pi (fun _ : Fin r => properVectorGaussian m) := by
  rw [← properColumns_entryArray_map m r,
    Measure.map_map (columnEntryArrayEquiv m r).symm.measurable
      (columnEntryArrayEquiv m r).measurable]
  have heq : (columnEntryArrayEquiv m r).symm ∘ columnEntryArrayEquiv m r = id := by
    funext cols
    exact (columnEntryArrayEquiv m r).symm_apply_apply cols
  rw [heq, Measure.map_id]

@[expose] noncomputable def idealGaussianColumns (m r : ℕ)
    (u : Fin (m * r) → ℝ × ℝ) : Fin r → EuclideanSpace ℂ (Fin m) :=
  (columnEntryArrayEquiv m r).symm (fun k => boxMuller (u k))

theorem idealGaussianColumns_measurable (m r : ℕ) : Measurable (idealGaussianColumns m r) :=
  (columnEntryArrayEquiv m r).symm.measurable.comp
    (Measurable.of_eval (fun k => measurable_boxMuller.comp (measurable_pi_apply k)))

theorem idealGaussianColumns_law (m r : ℕ) :
    (Measure.pi (fun _ : Fin (m * r) => uniform01.prod uniform01)).map
      (idealGaussianColumns m r) = Measure.pi (fun _ : Fin r => properVectorGaussian m) := by
  change (Measure.pi (fun _ : Fin (m * r) => uniform01.prod uniform01)).map
    ((columnEntryArrayEquiv m r).symm ∘ (fun u k => boxMuller (u k))) = _
  have hm : Measurable (fun u : Fin (m * r) → ℝ × ℝ =>
      fun k : Fin (m * r) => boxMuller (u k)) :=
    Measurable.of_eval (fun k => measurable_boxMuller.comp (measurable_pi_apply k))
  rw [← Measure.map_map (columnEntryArrayEquiv m r).symm.measurable hm,
    boxMullerArray_law, properColumns_entryArray_inverse_map]

theorem idealGaussianColumns_entry (m r : ℕ) (u : Fin (m * r) → ℝ × ℝ) (k : Fin (m * r)) :
    columnEntryArrayEquiv m r (idealGaussianColumns m r u) k = boxMuller (u k) := by
  exact congrArg (fun x : Fin (m * r) → ℂ => x k)
    ((columnEntryArrayEquiv m r).apply_symm_apply (fun k => boxMuller (u k)))

theorem properGaussian_rangeBadEvent_probability {m r : ℕ} (hr : 0 < r)
    (P : EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m))
    (hP : P.comp P = P) (hfin : Module.finrank ℂ P.range = r)
    (theta : ℝ) (htheta : 0 < theta) :
    (Measure.pi (fun _ : Fin r => properVectorGaussian m))
      (rangeBadEvent P 1 theta) ≤ ENNReal.ofReal ((r : ℝ) ^ 2 * theta ^ 2) := by
  let scale := fun cols : Fin r → EuclideanSpace ℂ (Fin m) =>
    fun j => (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • cols j
  have hscale : Measurable scale := by fun_prop
  have hlaw : (Measure.pi (fun _ : Fin r => stdGaussian (EuclideanSpace ℂ (Fin m)))).map
      scale = Measure.pi (fun _ : Fin r => properVectorGaussian m) := by
    have h := Measure.pi_map_pi
      (μ := fun _ : Fin r => stdGaussian (EuclideanSpace ℂ (Fin m)))
      (f := fun _ : Fin r => fun x : EuclideanSpace ℂ (Fin m) =>
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • x)
      (fun _ => (by fun_prop : Measurable (fun x : EuclideanSpace ℂ (Fin m) =>
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • x)).aemeasurable)
    simpa only [← properVectorGaussian_scaled] using h
  have hpre : scale ⁻¹' rangeBadEvent (r := r) P 1 theta =
      rangeBadEvent P (Real.sqrt 2)⁻¹ theta := by
    ext cols
    simp [rangeBadEvent, projectedColumns, scale]
  rw [← hlaw, Measure.map_apply hscale (isOpen_rangeBadEvent P 1 theta).measurableSet, hpre]
  have hsigma : 0 < (Real.sqrt 2)⁻¹ := by positivity
  have h := rangeBadEvent_probability hr P hP hfin (Real.sqrt 2)⁻¹ hsigma theta htheta
  have hvariance : 2 * ((Real.sqrt 2)⁻¹) ^ 2 = (1 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simpa only [hvariance, div_one] using h

#print axioms properColumns_entryArray_map
#print axioms properColumns_entryArray_inverse_map
#print axioms idealGaussianColumns_measurable
#print axioms idealGaussianColumns_law
#print axioms idealGaussianColumns_entry
#print axioms properGaussian_rangeBadEvent_probability
end SchurFormal.Gaussian
