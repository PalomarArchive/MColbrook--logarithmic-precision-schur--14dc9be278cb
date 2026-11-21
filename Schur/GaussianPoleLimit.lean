module

public import Schur.GaussianResolventPoles
public import Schur.GaussianFatou

/-! Finite residue disks and the normalized vector-pseudospectral area. -/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

theorem finitePole_normalized_area_lower {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (lam : ι → ℂ) (residue : ι → E) (F : ℂ → E)
    (eps b rho : ℝ) (heps : 0 < eps) (hb : 0 ≤ b) (hrho : 0 < rho)
    (hlam : ∀ i, ‖lam i‖ ≤ 2)
    (hsep : ∀ i j, i ≠ j → 2 * rho ≤ ‖lam i - lam j‖)
    (hrad : ∀ i, eps * ‖residue i‖ / (1 + eps * b) ≤ min rho 1)
    (hF : ∀ z, (∀ i, z ≠ lam i) → F z = ∑ i, (z - lam i)⁻¹ • residue i)
    (hrem : ∀ i z, ‖z - lam i‖ < rho →
      ‖∑ k ∈ Finset.univ.erase i, (z - lam k)⁻¹ • residue k‖ ≤ b) :
    ENNReal.ofReal ((∑ i, ‖residue i‖ ^ 2) / (1 + eps * b) ^ 2) ≤
      ENNReal.ofReal ((Real.pi * eps ^ 2)⁻¹) *
        volume ({z | 1 / eps < ‖F z‖} ∩ Metric.ball 0 3) := by
  classical
  let radius : ι → ℝ := fun i => eps * ‖residue i‖ / (1 + eps * b)
  let region : Set ℂ := {z | 1 / eps < ‖F z‖} ∩ Metric.ball 0 3
  let coeff : ℝ≥0∞ := ENNReal.ofReal ((Real.pi * eps ^ 2)⁻¹)
  have hden : 0 < 1 + eps * b := by positivity
  have hr (i : ι) : radius i ≤ rho := (hrad i).trans (min_le_left _ _)
  have hone (i : ι) : radius i ≤ 1 := (hrad i).trans (min_le_right _ _)
  have hdisks : ∀ i j, i ≠ j → radius i + radius j ≤ dist (lam i) (lam j) := by
    intro i j hij
    calc
      _ ≤ 2 * rho := by linarith [hr i, hr j]
      _ ≤ ‖lam i - lam j‖ := hsep i j hij
      _ = dist (lam i) (lam j) := (dist_eq_norm (lam i) (lam j)).symm
  have hsub : ∀ i z, z ∈ Metric.ball (lam i) (radius i) → z ≠ lam i → z ∈ region := by
    intro i z hz hzi
    have hdist : ‖z - lam i‖ < radius i := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hz
    have hnear : ‖z - lam i‖ < rho := hdist.trans_le (hr i)
    have hnot (j : ι) : z ≠ lam j := by
      by_cases hji : j = i
      · simpa only [hji] using hzi
      · intro heq
        have hgap := hsep i j (Ne.symm hji)
        have heqNorm : ‖lam i - lam j‖ = ‖z - lam i‖ := by
          rw [heq, norm_sub_rev]
        rw [heqNorm] at hgap
        linarith
    have hsplit : F z = (z - lam i)⁻¹ • residue i +
        ∑ k ∈ Finset.univ.erase i, (z - lam k)⁻¹ • residue k := by
      rw [hF z hnot]
      exact (Finset.add_sum_erase Finset.univ
        (fun k => (z - lam k)⁻¹ • residue k) (Finset.mem_univ i)).symm
    constructor
    · change 1 / eps < ‖F z‖
      rw [hsplit]
      exact pole_norm_gt_of_distance (lam i) z (residue i) _ eps b heps hb hzi
        (hrem i z hnear) hdist
    · rw [Metric.mem_ball, dist_zero_right]
      calc
        ‖z‖ = ‖(z - lam i) + lam i‖ := by congr 1; ring
        _ ≤ ‖z - lam i‖ + ‖lam i‖ := norm_add_le _ _
        _ < radius i + 2 := add_lt_add_of_lt_of_le hdist (hlam i)
        _ ≤ 3 := by linarith [hone i]
  have hraw := disjoint_disks_area_le lam radius region hdisks hsub
  have hmul : coeff * (∑ i, ENNReal.ofReal (radius i) ^ 2 * (NNReal.pi : ℝ≥0∞)) ≤
      coeff * volume region := by
    gcongr
  rw [Finset.mul_sum] at hmul
  have heach (i : ι) :
      coeff * (ENNReal.ofReal (radius i) ^ 2 * (NNReal.pi : ℝ≥0∞)) =
        ENNReal.ofReal (‖residue i‖ ^ 2 / (1 + eps * b) ^ 2) := by
    dsimp [coeff]
    rw [← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_pow (by dsimp [radius]; positivity),
      ← ENNReal.ofReal_mul (sq_nonneg (radius i)),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [radius]
    field_simp [Real.pi_ne_zero, heps.ne', hden.ne']
  have hsum :
      (∑ i, coeff * (ENNReal.ofReal (radius i) ^ 2 * (NNReal.pi : ℝ≥0∞))) =
        ENNReal.ofReal ((∑ i, ‖residue i‖ ^ 2) / (1 + eps * b) ^ 2) := by
    simp_rw [heach]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity), ← Finset.sum_div]
  rw [hsum] at hmul
  exact hmul

#print axioms finitePole_normalized_area_lower

end SchurFormal.Gaussian
