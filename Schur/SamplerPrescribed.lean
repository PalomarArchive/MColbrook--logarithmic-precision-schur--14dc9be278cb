module

public import Schur.SamplerFiniteEntry
public import Schur.SamplerRadialDomain
public import Schur.GaussianBoxMuller
public import Mathlib.Tactic

/-! The prescribed finite sampler at its accepted dyadic endpoints.
The continuous-to-dyadic coupling, fair-bit simulation and machine-code
refinement are separate from these pointwise arithmetic results. -/

public section
namespace SchurFormal

set_option backward.isDefEq.respectTransparency false

theorem samplerIdealEndpoint_eq_boxMuller (v : ℝ) (e : ℤ) (angular : ℝ) :
    samplerIdealEndpoint v e angular = Gaussian.boxMuller (v * (2 : ℝ) ^ e, angular) := by
  unfold samplerIdealEndpoint samplerCircle Gaussian.boxMuller Gaussian.unitRadius
  congr 1
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul,
    mul_zero, mul_one, add_zero, zero_add, sub_zero, zero_sub, neg_zero]

theorem samplerIdealEndpoint_norm_le (ell : ℕ) (v : ℝ) (e : ℤ) (angular : ℝ)
    (hv : 1 ≤ v) (hv2 : v ≤ 2)
    (hlo : 2 * dyadicValue ell ≤ v * (2 : ℝ) ^ e)
    (hhi : v * (2 : ℝ) ^ e ≤ 1 - 2 * dyadicValue ell) :
    ‖samplerIdealEndpoint v e angular‖ ≤ (Nat.ceil (Real.sqrt (ell : ℝ)) : ℝ) := by
  have h := (samplerAcceptedRadial_domain ell v e hv hv2 hlo hhi).2.2
  rw [samplerIdealEndpoint, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), samplerCircle_norm, mul_one]
  exact (Real.sqrt_le_sqrt h).trans (Nat.le_ceil _)

theorem samplerFiniteEntry_prescribed (b : ℕ) (hb : 2 ≤ b) (ell : ℕ) (hell : 19 ≤ ell)
    (ζ : ℝ) (hζ : 0 < ζ) (hζ1 : ζ ≤ 1 / 4) (v : ℝ) (e : ℤ) (angular : ℝ)
    (hv : 1 ≤ v) (hv2 : v ≤ 2) (hang0 : 0 ≤ angular) (hang1 : angular ≤ 1)
    (hlo : 2 * dyadicValue ell ≤ v * (2 : ℝ) ^ e)
    (hhi : v * (2 : ℝ) ^ e ≤ 1 - 2 * dyadicValue ell)
    (hprecision : roundingUnit b ≤ ζ * dyadicValue ell /
      ((2 : ℝ) ^ 60 * ((ell : ℝ) + 1) ^ 2 *
        ((samplerSeriesCount ell ζ : ℝ) + 1) ^ 2)) :
    0 < -samplerRangeLog b (samplerSeriesCount ell ζ) v e ∧
      ‖samplerFiniteEntry b (samplerSeriesCount ell ζ) v e angular -
        Gaussian.boxMuller (v * (2 : ℝ) ^ e, angular)‖ ≤ ζ / 16 := by
  let J := samplerSeriesCount ell ζ
  let a := dyadicValue ell
  let H := (ell : ℝ) + 1
  let u := roundingUnit b
  have hu0 : 0 ≤ u := (roundingUnit_pos b).le
  have ha : 0 < a := by dsimp [a, dyadicValue]; positivity
  have ha1 : a ≤ 1 / 4 := samplerDyadic_le_quarter ell (by omega)
  have hH : 1 ≤ H := by dsimp [H]; nlinarith [show (0 : ℝ) ≤ ell by positivity]
  have hζa : ζ * a ≤ 1 := by
    have h := mul_le_mul hζ1 ha1 ha.le (by norm_num : (0 : ℝ) ≤ 1 / 4)
    nlinarith
  have hs := samplerPrecision_scaled u H ζ a J hu0 hH hζ ha hζa hprecision
  obtain ⟨hu, hsmall, hsmall2⟩ := samplerPrecision_basic u J hu0 hs
  have hJ : 32 ≤ J := samplerSeriesCount_ge32 ell ζ
  have htail := samplerSeriesCount_tail ell ζ hζ
  have hlog := samplerPrecision_log_guard u H ζ a J hu0 hH hζ hζ1 ha hprecision htail
  obtain ⟨hpi, htrig⟩ := samplerPrecision_pi_trig_guards u J hu0 hJ hs
  obtain ⟨he, hTlo, hThi⟩ := samplerAcceptedRadial_domain ell v e hv hv2 hlo hhi
  obtain ⟨hguard, herr⟩ := samplerFiniteEntry_arithmetic b hb J hJ v e angular
    (ell : ℝ) a (by positivity) ha ha1 he hv hv2 hang0 hang1 hu hsmall hsmall2
    hTlo hThi hlog hpi htrig
  refine ⟨hguard, ?_⟩
  rw [← samplerIdealEndpoint_eq_boxMuller]
  exact samplerEntry_budget _ u H ζ a J hu0 hH hζ ha hprecision htail herr

end SchurFormal
