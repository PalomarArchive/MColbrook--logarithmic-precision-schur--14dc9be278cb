module
public import Schur.GaussianRejection
public import Schur.GaussianRowUnitary

/-! Exact ideal Gaussian row law and the full-measure open-uniform support
for the physical Box--Muller packet coupling. -/

public section
namespace SchurFormal.Gaussian
open MeasureTheory SchurFormal.Quantization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem properRows_entryArray_map (n : ℕ) :
    (Measure.pi (fun _ : Fin n => properVectorGaussian n)).map (rowEntryArrayEquiv n) =
      Measure.pi (fun _ : Fin (n * n) => complexGaussian 0 1) := by
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (n * n) => ℂ)
    (finProdFinEquiv : Fin n × Fin n ≃ Fin (n * n))
  have heq : (rowEntryArrayEquiv n : _ → _) = e ∘ rowScalarEquiv n n := by
    funext rows k
    simp [rowEntryArrayEquiv, e, rowScalarEquiv, MeasurableEquiv.piCongrLeft,
      Equiv.piCongrLeft, Equiv.piCongrLeft']
  rw [heq, ← Measure.map_map e.measurable (rowScalarEquiv n n).measurable,
    properRows_scalar_law]
  exact Measure.pi_map_piCongrLeft finProdFinEquiv
    (fun _ : Fin (n * n) => complexGaussian 0 1)

theorem properRows_entryArray_inverse_map (n : ℕ) :
    (Measure.pi (fun _ : Fin (n * n) => complexGaussian 0 1)).map
      (rowEntryArrayEquiv n).symm = Measure.pi (fun _ : Fin n => properVectorGaussian n) := by
  rw [← properRows_entryArray_map n,
    Measure.map_map (rowEntryArrayEquiv n).symm.measurable (rowEntryArrayEquiv n).measurable]
  have heq : (rowEntryArrayEquiv n).symm ∘ rowEntryArrayEquiv n = id := by
    funext rows
    exact (rowEntryArrayEquiv n).symm_apply_apply rows
  rw [heq, Measure.map_id]

@[expose] noncomputable def idealGaussianRows (n : ℕ)
    (u : Fin (n * n) → ℝ × ℝ) : Fin n → EuclideanSpace ℂ (Fin n) :=
  (rowEntryArrayEquiv n).symm (fun k => boxMuller (u k))

theorem idealGaussianRows_measurable (n : ℕ) : Measurable (idealGaussianRows n) :=
  (rowEntryArrayEquiv n).symm.measurable.comp
    (Measurable.of_eval (fun k => measurable_boxMuller.comp (measurable_pi_apply k)))

theorem idealGaussianRows_law (n : ℕ) :
    (Measure.pi (fun _ : Fin (n * n) => uniform01.prod uniform01)).map (idealGaussianRows n) =
      Measure.pi (fun _ : Fin n => properVectorGaussian n) := by
  change (Measure.pi (fun _ : Fin (n * n) => uniform01.prod uniform01)).map
    ((rowEntryArrayEquiv n).symm ∘ (fun u k => boxMuller (u k))) = _
  have hm : Measurable (fun u : Fin (n * n) → ℝ × ℝ =>
      fun k : Fin (n * n) => boxMuller (u k)) := by
    exact Measurable.of_eval (fun k =>
      measurable_boxMuller.comp (measurable_pi_apply k))
  rw [← Measure.map_map (rowEntryArrayEquiv n).symm.measurable hm,
    boxMullerArray_law, properRows_entryArray_inverse_map]

theorem idealGaussianRows_entry (n : ℕ) (u : Fin (n * n) → ℝ × ℝ) (k : Fin (n * n)) :
    rowEntryArrayEquiv n (idealGaussianRows n u) k = boxMuller (u k) := by
  exact congrArg (fun x : Fin (n * n) → ℂ => x k)
    ((rowEntryArrayEquiv n).apply_symm_apply (fun k => boxMuller (u k)))

end SchurFormal.Gaussian

namespace SchurFormal.Quantization
open MeasureTheory
set_option autoImplicit false

theorem uniformPairs_angular (K : ℕ) (i : Fin K) :
    (Measure.pi (fun _ : Fin K => uniform01.prod uniform01)).map (fun u => (u i).2) =
      uniform01 := by
  change (Measure.pi (fun _ : Fin K => uniform01.prod uniform01)).map
    (Prod.snd ∘ Function.eval i) = _
  rw [← Measure.map_map measurable_snd (measurable_pi_apply i),
    uniformPairs_eval, Measure.map_snd_prod]
  simp

theorem uniformPairs_support_ae (K : ℕ) :
    ∀ᵐ u ∂Measure.pi (fun _ : Fin K => uniform01.prod uniform01),
      ∀ i, (u i).1 ∈ Set.Ioo 0 1 ∧ (u i).2 ∈ Set.Ioo 0 1 := by
  rw [ae_all_iff]
  intro i
  have hs : ∀ᵐ x ∂uniform01, x ∈ Set.Ioo 0 1 :=
    ae_restrict_mem measurableSet_Ioo
  have hr : ∀ᵐ u ∂Measure.pi (fun _ : Fin K => uniform01.prod uniform01),
      (u i).1 ∈ Set.Ioo 0 1 := by
    have hmap := hs
    rw [← uniformPairs_radial K i] at hmap
    exact (ae_map_iff (measurable_fst.comp (measurable_pi_apply i)).aemeasurable measurableSet_Ioo).mp hmap
  have ha : ∀ᵐ u ∂Measure.pi (fun _ : Fin K => uniform01.prod uniform01),
      (u i).2 ∈ Set.Ioo 0 1 := by
    have hmap := hs
    rw [← uniformPairs_angular K i] at hmap
    exact (ae_map_iff (measurable_snd.comp (measurable_pi_apply i)).aemeasurable measurableSet_Ioo).mp hmap
  exact hr.and ha

#print axioms SchurFormal.Gaussian.properRows_entryArray_map
#print axioms SchurFormal.Gaussian.properRows_entryArray_inverse_map
#print axioms SchurFormal.Gaussian.idealGaussianRows_measurable
#print axioms SchurFormal.Gaussian.idealGaussianRows_law
#print axioms SchurFormal.Gaussian.idealGaussianRows_entry
#print axioms uniformPairs_angular
#print axioms uniformPairs_support_ae
end SchurFormal.Quantization
