module

public import Schur.GaussianBitCoupling
public import Schur.UniformQuantizationEvents

public section
namespace SchurFormal.Quantization
open MeasureTheory
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem uniformPairs_eval (K : ℕ) (i : Fin K) :
    (Measure.pi (fun _ : Fin K => uniform01.prod uniform01)).map (Function.eval i) =
      uniform01.prod uniform01 := by
  rw [Measure.pi_map_eval]
  simp

theorem uniformPairs_radial (K : ℕ) (i : Fin K) :
    (Measure.pi (fun _ : Fin K => uniform01.prod uniform01)).map (fun u => (u i).1) =
      uniform01 := by
  change (Measure.pi (fun _ : Fin K => uniform01.prod uniform01)).map
    (Prod.fst ∘ Function.eval i) = _
  rw [← Measure.map_map measurable_fst (measurable_pi_apply i),
    uniformPairs_eval, Measure.map_fst_prod]
  simp

theorem radialRejection_measure (K m : ℕ) (i : Fin K) (a : ℝ)
    (ha : 0 < a) (hmesh : 1 / ((2 ^ m : ℕ) : ℝ) ≤ a) :
    (Measure.pi (fun _ : Fin K => uniform01.prod uniform01))
      {u | (u i).1 ∈ rejection (2 ^ m) a} ≤ ENNReal.ofReal (6 * a) := by
  have hm : Measurable (fun u : Fin K → ℝ × ℝ => (u i).1) := by fun_prop
  have hmap := Measure.map_apply (μ := Measure.pi (fun _ : Fin K => uniform01.prod uniform01)) hm (rejection_measurable (2 ^ m) a)
  rw [uniformPairs_radial] at hmap
  change (Measure.pi (fun _ : Fin K => uniform01.prod uniform01))
    ((fun u : Fin K → ℝ × ℝ => (u i).1) ⁻¹' rejection (2 ^ m) a) ≤ _
  rw [← hmap]
  exact rejection_measure (by positivity) ha hmesh

theorem anyRadialRejection_measure (K m : ℕ) (a : ℝ)
    (ha : 0 < a) (hmesh : 1 / ((2 ^ m : ℕ) : ℝ) ≤ a) :
    (Measure.pi (fun _ : Fin K => uniform01.prod uniform01))
      {u | ∃ i, (u i).1 ∈ rejection (2 ^ m) a} ≤
        ENNReal.ofReal (6 * (K : ℝ) * a) := by
  classical
  have hs : {u : Fin K → ℝ × ℝ | ∃ i, (u i).1 ∈ rejection (2 ^ m) a} =
      ⋃ i : Fin K, {u | (u i).1 ∈ rejection (2 ^ m) a} := by
    ext u
    simp
  rw [hs]
  calc
    _ ≤ ∑ i : Fin K,
        (Measure.pi (fun _ : Fin K => uniform01.prod uniform01))
          {u | (u i).1 ∈ rejection (2 ^ m) a} :=
      measure_iUnion_fintype_le _ _
    _ ≤ ∑ _i : Fin K, ENNReal.ofReal (6 * a) := by
      apply Finset.sum_le_sum
      intro i hi
      exact radialRejection_measure K m i a ha hmesh
    _ = ENNReal.ofReal (6 * (K : ℝ) * a) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg K)]
      congr 1
      ring

end SchurFormal.Quantization
