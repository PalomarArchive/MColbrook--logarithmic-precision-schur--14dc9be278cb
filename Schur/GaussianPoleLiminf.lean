module

public import Schur.GaussianPoleLimit

/-! The finite-pole lower limit with explicit local separation and remainder data. -/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

theorem finitePole_area_liminf_of_data {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (lam : ι → ℂ) (residue : ι → E) (F : ℂ → E)
    (b rho : ℝ) (hb : 0 ≤ b) (hrho : 0 < rho)
    (hlam : ∀ i, ‖lam i‖ ≤ 2)
    (hsep : ∀ i j, i ≠ j → 2 * rho ≤ ‖lam i - lam j‖)
    (hF : ∀ z, (∀ i, z ≠ lam i) → F z = ∑ i, (z - lam i)⁻¹ • residue i)
    (hrem : ∀ i z, ‖z - lam i‖ < rho →
      ‖∑ k ∈ Finset.univ.erase i, (z - lam k)⁻¹ • residue k‖ ≤ b)
    (eps : ℕ → ℝ) (heps : ∀ k, 0 < eps k) (hzero : Tendsto eps atTop (nhds 0)) :
    ENNReal.ofReal (∑ i, ‖residue i‖ ^ 2) ≤
      liminf (fun k => ENNReal.ofReal ((Real.pi * (eps k) ^ 2)⁻¹) *
        volume ({z | 1 / eps k < ‖F z‖} ∩ Metric.ball 0 3)) atTop := by
  have hmin : 0 < min rho 1 := lt_min hrho (by norm_num)
  have hrad (i : ι) : Tendsto
      (fun k => eps k * ‖residue i‖ / (1 + eps k * b)) atTop (nhds 0) := by
    have hc : ContinuousAt (fun e : ℝ => e * ‖residue i‖ / (1 + e * b)) 0 := by
      exact (continuousAt_id.mul continuousAt_const).div
        (continuousAt_const.add (continuousAt_id.mul continuousAt_const)) (by simp)
    simpa only [Function.comp_def, zero_mul, add_zero, zero_div] using hc.tendsto.comp hzero
  have hsmall : ∀ᶠ k in atTop, ∀ i, eps k * ‖residue i‖ / (1 + eps k * b) ≤ min rho 1 := by
    apply Filter.eventually_all.mpr
    intro i
    exact ((hrad i).eventually (Iio_mem_nhds hmin)).mono (fun _ h => h.le)
  have hc : ContinuousAt
      (fun e : ℝ => (∑ i, ‖residue i‖ ^ 2) / (1 + e * b) ^ 2) 0 := by
    exact continuousAt_const.div
      ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).pow 2) (by simp)
  have hreal : Tendsto
      (fun k => (∑ i, ‖residue i‖ ^ 2) / (1 + eps k * b) ^ 2) atTop
      (nhds (∑ i, ‖residue i‖ ^ 2)) := by
    simpa only [Function.comp_def, zero_mul, add_zero, one_pow, div_one] using hc.tendsto.comp hzero
  have hlow : Tendsto
      (fun k => ENNReal.ofReal ((∑ i, ‖residue i‖ ^ 2) / (1 + eps k * b) ^ 2)) atTop
      (nhds (ENNReal.ofReal (∑ i, ‖residue i‖ ^ 2))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp hreal
  have hle : ∀ᶠ k in atTop,
      ENNReal.ofReal ((∑ i, ‖residue i‖ ^ 2) / (1 + eps k * b) ^ 2) ≤
        ENNReal.ofReal ((Real.pi * (eps k) ^ 2)⁻¹) *
          volume ({z | 1 / eps k < ‖F z‖} ∩ Metric.ball 0 3) := by
    filter_upwards [hsmall] with k hk
    exact finitePole_normalized_area_lower lam residue F (eps k) b rho (heps k) hb hrho
      hlam hsep hk hF hrem
  calc
    _ = liminf (fun k => ENNReal.ofReal
        ((∑ i, ‖residue i‖ ^ 2) / (1 + eps k * b) ^ 2)) atTop := hlow.liminf_eq.symm
    _ ≤ _ := Filter.liminf_le_liminf hle

#print axioms finitePole_area_liminf_of_data

end SchurFormal.Gaussian
