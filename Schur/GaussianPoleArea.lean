module

public import Schur.GaussianArea

/-! Deterministic residue disks for vector-valued resolvent columns. -/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace SchurFormal.Gaussian

set_option backward.isDefEq.respectTransparency false

/-- A bounded remainder cannot cancel the inverse-distance pole near its centre. -/
theorem pole_norm_gt_of_distance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a z : ℂ) (residue remainder : E) (eps b : ℝ)
    (heps : 0 < eps) (hb : 0 ≤ b)
    (hz : z ≠ a) (hremainder : ‖remainder‖ ≤ b)
    (hdist : ‖z - a‖ < eps * ‖residue‖ / (1 + eps * b)) :
    1 / eps < ‖(z - a)⁻¹ • residue + remainder‖ := by
  have hdpos : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hden : 0 < 1 + eps * b := by positivity
  have hdist' : ‖z - a‖ * (1 + eps * b) < eps * ‖residue‖ :=
    (lt_div_iff₀ hden).mp hdist
  have hpole : 1 / eps + b < ‖(z - a)⁻¹ • residue‖ := by
    rw [norm_smul, norm_inv]
    have hmul : (1 / eps + b) * ‖z - a‖ < ‖residue‖ := by
      apply (mul_lt_mul_iff_left₀ heps).mp
      field_simp
      nlinarith [hdist']
    calc
      _ < ‖residue‖ / ‖z - a‖ := (lt_div_iff₀ hdpos).mpr hmul
      _ = ‖z - a‖⁻¹ * ‖residue‖ := by ring
  have htri : ‖(z - a)⁻¹ • residue‖ ≤
      ‖(z - a)⁻¹ • residue + remainder‖ + b := by
    calc
      _ = ‖((z - a)⁻¹ • residue + remainder) - remainder‖ := by congr 1; abel
      _ ≤ ‖(z - a)⁻¹ • residue + remainder‖ + ‖remainder‖ := norm_sub_le _ _
      _ ≤ ‖(z - a)⁻¹ • residue + remainder‖ + b := by linarith [hremainder]
  linarith

#print axioms pole_norm_gt_of_distance

/-- A residue gives a disk of vector-pseudospectral area. A single pole point
has zero area, so the totalised inverse at that point is immaterial. -/
theorem pole_disk_area_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (a : ℂ) (residue : E) (F remainder : ℂ → E) (eps b : ℝ)
    (heps : 0 < eps) (hb : 0 ≤ b)
    (ha : ‖a‖ ≤ 2)
    (hradius : eps * ‖residue‖ / (1 + eps * b) ≤ 1)
    (hF : ∀ z, ‖z - a‖ < eps * ‖residue‖ / (1 + eps * b) → z ≠ a →
      F z = (z - a)⁻¹ • residue + remainder z)
    (hremainder : ∀ z, ‖z - a‖ < eps * ‖residue‖ / (1 + eps * b) →
      ‖remainder z‖ ≤ b) :
    ENNReal.ofReal (eps * ‖residue‖ / (1 + eps * b)) ^ 2 *
      (NNReal.pi : ℝ≥0∞) ≤
      volume ({z | 1 / eps < ‖F z‖} ∩ Metric.ball 0 3) := by
  let radius := eps * ‖residue‖ / (1 + eps * b)
  let S : Set ℂ := {z | 1 / eps < ‖F z‖} ∩ Metric.ball 0 3
  have hsub : Metric.ball a radius ⊆ S ∪ {a} := by
    intro z hz
    by_cases heq : z = a
    · exact Or.inr heq
    · apply Or.inl
      have hdist : ‖z - a‖ < radius := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
      constructor
      · change 1 / eps < ‖F z‖
        rw [hF z hdist heq]
        exact pole_norm_gt_of_distance a z residue (remainder z) eps b heps hb
          heq (hremainder z hdist) hdist
      · rw [Metric.mem_ball, dist_zero_right]
        calc
          ‖z‖ = ‖(z - a) + a‖ := by congr 1; ring
          _ ≤ ‖z - a‖ + ‖a‖ := norm_add_le _ _
          _ < radius + 2 := add_lt_add_of_lt_of_le hdist ha
          _ ≤ 3 := by dsimp [radius]; linarith
  calc
    _ = volume (Metric.ball a radius) := (Complex.volume_ball a radius).symm
    _ ≤ volume (S ∪ {a}) := measure_mono hsub
    _ ≤ volume S + volume ({a} : Set ℂ) := measure_union_le _ _
    _ = volume S := by simp

#print axioms pole_disk_area_le

/-- Areas of disjoint disks add even when the containment excludes their
finitely many centres. No measurability of the containing set is needed. -/
theorem disjoint_disks_area_le {ι : Type*} [Fintype ι] (a : ι → ℂ) (radius : ι → ℝ)
    (S : Set ℂ)
    (hseparated : ∀ i j, i ≠ j → radius i + radius j ≤ dist (a i) (a j))
    (hsubset : ∀ i z, z ∈ Metric.ball (a i) (radius i) → z ≠ a i → z ∈ S) :
    (∑ i, ENNReal.ofReal (radius i) ^ 2 * (NNReal.pi : ℝ≥0∞)) ≤ volume S := by
  classical
  have hd : Pairwise (fun i j => Disjoint (Metric.ball (a i) (radius i))
      (Metric.ball (a j) (radius j))) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hzi hzj
    have hi : dist (a i) z < radius i := by
      simpa only [Metric.mem_ball, dist_comm] using hzi
    have hj : dist z (a j) < radius j := Metric.mem_ball.mp hzj
    have htri := dist_triangle (a i) z (a j)
    have hsep := hseparated i j hij
    linarith
  have hsub : (⋃ i, Metric.ball (a i) (radius i)) ⊆ S ∪ Set.range a := by
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    by_cases heq : z = a i
    · exact Or.inr ⟨i, heq.symm⟩
    · exact Or.inl (hsubset i z hi heq)
  calc
    _ = ∑ i, volume (Metric.ball (a i) (radius i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (Complex.volume_ball (a i) (radius i)).symm
    _ = volume (⋃ i, Metric.ball (a i) (radius i)) := by
      rw [measure_iUnion hd (fun _ => Metric.isOpen_ball.measurableSet), tsum_fintype]
    _ ≤ volume (S ∪ Set.range a) := measure_mono hsub
    _ ≤ volume S + volume (Set.range a) := measure_union_le _ _
    _ = volume S := by rw [(Set.finite_range a).measure_zero volume]; simp

#print axioms disjoint_disks_area_le

end SchurFormal.Gaussian
