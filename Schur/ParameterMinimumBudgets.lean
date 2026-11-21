module

public import Schur.ExplicitParameters

public section
namespace SchurFormal.ExplicitSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

structure MinimumBudgets (x : Parameters) : Prop where
  formation_tolerance : x.nu ≤ x.delta / 48
  formation_gap : x.nu ≤ x.r / (32 * x.sigma * x.t)
  global_tolerance : x.mu ≤ x.delta / 12
  global_gap : x.mu ≤ x.g0 / (32 * x.sigma * x.K0)
  global_margin : x.mu ≤ x.eta / (4 * x.K0)
  level_sum : x.d ≤ x.mu / (x.D : ℝ)
  level_margin : x.d ≤ x.eta / (16 * (x.n : ℝ) * x.K)
  rank_trace : x.tau ≤ 1 / (16 * (x.n : ℝ))
  projector_product : x.tau ≤ x.epsilon / (4 * x.VG)
  sampling_quarter : x.zeta ≤ 1 / 4
  sampling_range : x.zeta ≤ x.epsilon / (16 * x.K * (x.n : ℝ))
  sampling_formation : x.zeta ≤ x.nu / (8 * x.gamma * x.sigma)

theorem parameters_minimumBudgets (n : ℕ) (delta p sigma : ℝ) :
    MinimumBudgets (parameters n delta p sigma) := by
  constructor
  · exact min_le_left _ _
  · exact min_le_right _ _
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)
  · exact min_le_left _ _
  · exact min_le_right _ _
  · exact min_le_left _ _
  · exact min_le_right _ _
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

theorem parameters_gridDepth_source (n : ℕ) (delta p sigma : ℝ) :
    (parameters n delta p sigma).H =
      Nat.ceil (Real.log (32 / (parameters n delta p sigma).g0) / Real.log 2) := by
  let x := parameters n delta p sigma
  have hr : 0 < x.r := dyadicRootDown_pos _ _
  have heq : 64 / x.r = 32 / x.g0 := by
    change 64 / x.r = 32 / (x.r / 2)
    field_simp
    ring
  change gridDepth x.r = _
  rw [gridDepth, heq]

theorem parameters_samplerSeries_source (n : ℕ) (delta p sigma : ℝ) :
    (parameters n delta p sigma).J =
      32 + Nat.ceil (Real.log
        ((2 : ℝ) ^ 16 * (((parameters n delta p sigma).ell : ℝ) + 1) /
          ((parameters n delta p sigma).zeta * dyadicValue (parameters n delta p sigma).ell)) /
            Real.log 2) := rfl

end SchurFormal.ExplicitSchedule
