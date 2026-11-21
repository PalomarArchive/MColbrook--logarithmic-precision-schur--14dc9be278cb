module
public import Schur.GaussianEntryArrays
public import Schur.GaussianProperVectors
public section
namespace SchurFormal.Gaussian
open MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

@[expose] def rowScalarEquiv (m n : ℕ) :
    (Fin m → EuclideanSpace ℂ (Fin n)) ≃ᵐ (Fin m × Fin n → ℂ) where
  toFun := fun rows ij => (rows ij.1).ofLp ij.2
  invFun := fun entries i => WithLp.toLp 2 (fun j => entries (i,j))
  left_inv := by
    intro rows
    funext i
    apply WithLp.ofLp_injective
    rfl
  right_inv := by
    intro entries
    funext ij
    rfl
  measurable_toFun := by
    change Measurable (fun rows : Fin m → EuclideanSpace ℂ (Fin n) =>
      fun ij : Fin m × Fin n => (rows ij.1).ofLp ij.2)
    fun_prop
  measurable_invFun := by
    change Measurable (fun entries : Fin m × Fin n → ℂ =>
      fun i : Fin m => WithLp.toLp 2 (fun j => entries (i,j)))
    apply Measurable.of_eval
    intro i
    exact (MeasurableEquiv.toLp 2 (Fin n → ℂ)).measurable.comp (by fun_prop)

theorem properRows_scalar_law (m n : ℕ) :
    (Measure.pi (fun _ : Fin m => properVectorGaussian n)).map (rowScalarEquiv m n) =
      Measure.pi (fun _ : Fin m × Fin n => complexGaussian 0 1) := by
  have hoflp : Measurable (WithLp.ofLp : EuclideanSpace ℂ (Fin n) → (Fin n → ℂ)) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℂ)).symm.measurable
  have htolp : Measurable (WithLp.toLp 2 : (Fin n → ℂ) → EuclideanSpace ℂ (Fin n)) :=
    (MeasurableEquiv.toLp 2 (Fin n → ℂ)).measurable
  have hcoord : (properVectorGaussian n).map WithLp.ofLp =
      Measure.pi (fun _ : Fin n => complexGaussian 0 1) := by
    unfold properVectorGaussian
    rw [Measure.map_map hoflp htolp]
    exact Measure.map_id
  have h1 := Measure.pi_map_pi
    (μ := fun _ : Fin m => properVectorGaussian n)
    (f := fun _ : Fin m => WithLp.ofLp)
    (fun _ => hoflp.aemeasurable)
  simp only [hcoord] at h1
  have h2 := scalarPi_uncurry_map (ι := Fin m) (κ := Fin n) (complexGaussian 0 1)
  calc
    _ = ((Measure.pi (fun _ : Fin m => properVectorGaussian n)).map
        (fun rows i => (rows i).ofLp)).map (MeasurableEquiv.curry (Fin m) (Fin n) ℂ).symm := by
      rw [Measure.map_map (MeasurableEquiv.curry (Fin m) (Fin n) ℂ).symm.measurable
        (by fun_prop)]
      rfl
    _ = _ := by rw [h1, h2]

theorem properRows_scalar_inverse_law (m n : ℕ) :
    (Measure.pi (fun _ : Fin m × Fin n => complexGaussian 0 1)).map
      (rowScalarEquiv m n).symm =
        Measure.pi (fun _ : Fin m => properVectorGaussian n) := by
  rw [← properRows_scalar_law m n,
    Measure.map_map (rowScalarEquiv m n).symm.measurable (rowScalarEquiv m n).measurable]
  have heq : (rowScalarEquiv m n).symm ∘ rowScalarEquiv m n = id := by
    funext rows
    exact (rowScalarEquiv m n).symm_apply_apply rows
  rw [heq, Measure.map_id]

@[expose] def transposeRows (n : ℕ)
    (rows : Fin n → EuclideanSpace ℂ (Fin n)) :
    Fin n → EuclideanSpace ℂ (Fin n) :=
  fun i => WithLp.toLp 2 (fun j => (rows j).ofLp i)

theorem transposeRows_measurable (n : ℕ) : Measurable (transposeRows n) := by
  apply Measurable.of_eval
  intro i
  exact (MeasurableEquiv.toLp 2 (Fin n → ℂ)).measurable.comp (by fun_prop)

theorem properRows_transpose_law (n : ℕ) :
    (Measure.pi (fun _ : Fin n => properVectorGaussian n)).map (transposeRows n) =
      Measure.pi (fun _ : Fin n => properVectorGaussian n) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n × Fin n => ℂ)
    (Equiv.prodComm (Fin n) (Fin n))
  have he : (Measure.pi (fun _ : Fin n × Fin n => complexGaussian 0 1)).map e =
      Measure.pi (fun _ : Fin n × Fin n => complexGaussian 0 1) :=
    Measure.pi_map_piCongrLeft (Equiv.prodComm (Fin n) (Fin n))
      (fun _ : Fin n × Fin n => complexGaussian 0 1)
  have hf : transposeRows n =
      (rowScalarEquiv n n).symm ∘ e ∘ rowScalarEquiv n n := by
    funext rows
    apply funext
    intro i
    apply WithLp.ofLp_injective
    funext j
    simp [transposeRows, rowScalarEquiv, e, MeasurableEquiv.piCongrLeft,
      Equiv.piCongrLeft, Equiv.piCongrLeft']
  rw [hf, ← Measure.map_map (rowScalarEquiv n n).symm.measurable
      (e.measurable.comp (rowScalarEquiv n n).measurable),
    ← Measure.map_map e.measurable (rowScalarEquiv n n).measurable,
    properRows_scalar_law, he, properRows_scalar_inverse_law]

@[expose] def leftRows {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n))
    (rows : Fin n → EuclideanSpace ℂ (Fin n)) :
    Fin n → EuclideanSpace ℂ (Fin n) :=
  fun i => WithLp.toLp 2 (fun j =>
    (U (WithLp.toLp 2 (fun k => (rows k).ofLp j))).ofLp i)

theorem properRows_left_unitary_law {n : ℕ}
    (U : EuclideanSpace ℂ (Fin n) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n)) :
    (Measure.pi (fun _ : Fin n => properVectorGaussian n)).map (leftRows U) =
      Measure.pi (fun _ : Fin n => properVectorGaussian n) := by
  let f : (Fin n → EuclideanSpace ℂ (Fin n)) →
      (Fin n → EuclideanSpace ℂ (Fin n)) := fun rows i => U (rows i)
  have hf : Measurable f := by fun_prop
  have hlaw : (Measure.pi (fun _ : Fin n => properVectorGaussian n)).map f =
      Measure.pi (fun _ : Fin n => properVectorGaussian n) := by
    have h := Measure.pi_map_pi
      (μ := fun _ : Fin n => properVectorGaussian n)
      (f := fun _ : Fin n => U)
      (fun _ => U.continuous.measurable.aemeasurable)
    simpa only [properVectorGaussian_map_unitary] using h
  have heq : leftRows U = transposeRows n ∘ f ∘ transposeRows n := by rfl
  rw [heq, ← Measure.map_map (transposeRows_measurable n)
      (hf.comp (transposeRows_measurable n)),
    ← Measure.map_map hf (transposeRows_measurable n),
    properRows_transpose_law, hlaw, properRows_transpose_law]

end SchurFormal.Gaussian
