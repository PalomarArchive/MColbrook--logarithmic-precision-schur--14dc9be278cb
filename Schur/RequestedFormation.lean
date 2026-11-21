module
public import Schur.FormationConditioned
public import Schur.RequestSplitBudgets
public import Schur.GaussianInitialCoupling
public section
namespace SchurFormal.ExplicitSchedule
open Gaussian MatrixNewton ControlGrowth PrecisionSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem requested_formation_conditioned (n kd kp b : ℕ)
    (hv : Valid n kd kp) (hb : requestedPrecision n kd kp ≤ b)
    (A G Ghat : Matrix (Fin n) (Fin n) ℂ) (hA : spectralNorm A ≤ 1)
    (hG : ∀ i j, ‖G i j‖ ≤ (requestParameters n kd kp).W)
    (hSample : ∀ i j, ‖Ghat i j-G i j‖ ≤ (requestParameters n kd kp).zeta)
    (hRegular : HasSeparatedConditionedSimpleBasis
      (A+((((requestParameters n kd kp).gamma/Real.sqrt (n : ℝ) : ℝ) : ℂ)•G))
      (requestParameters n kd kp).t (requestParameters n kd kp).r) :
    let p := requestParameters n kd kp
    ∃ (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ),
      formationInput b p.gamma A Ghat=similarDiagonal V lam ∧
      spectralNorm (similarDiagonal V lam) ≤ 3/2 ∧
      spectralNorm (A-similarDiagonal V lam) ≤ p.delta/3 ∧
      spectralNorm (V : Matrix (Fin n) (Fin n) ℂ)*
        spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ p.K0 ∧
      Function.Injective lam ∧
      ∀ i j, i ≠ j → p.g0 ≤ ‖lam i-lam j‖ := by
  let p := requestParameters n kd kp
  let q := (2 : ℝ)^20*(n : ℝ)^6*roundingUnit b
  have hp := valid_parameters_domain n kd kp hv
  have hm : MinimumBudgets p := parameters_minimumBudgets n _ _ _
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hv.1
  have hu := (roundingUnit_pos b).le
  have hpn : p.n=n := rfl
  have hrows (i : Fin 10) : q ≤ accuracyRow p.toData i := by
    simpa only [q,roundingUnit,hpn] using directPrecision_rows p.toData hp b hb i
  have hq : q ≤ 1/4 := by simpa [accuracyRow] using hrows (0 : Fin 10)
  have hform : q ≤ p.nu/(64*p.sigma*(1+p.gamma*p.W)) := by
    simpa [accuracyRow] using hrows (1 : Fin 10)
  have hn26 : (n : ℝ)^2 ≤ (n : ℝ)^6 :=
    pow_le_pow_right₀ hn1 (by decide : 2≤6)
  have hC0 : (1 : ℝ) ≤ 2^20 := by norm_num
  have hD : (n : ℝ)^2*roundingUnit b ≤ q := by
    apply mul_le_mul_of_nonneg_right _ hu
    calc
      _ ≤ (n : ℝ)^6 := hn26
      _ ≤ (2 : ℝ)^20*(n : ℝ)^6 := by nlinarith [pow_nonneg (show (0 : ℝ) <= n from Nat.cast_nonneg n) 6]
  have hW : (1 : ℝ) ≤ p.W := by
    change (1 : ℝ) ≤ cutoffWidth n (dyadicValue kp)
    exact_mod_cast cutoffWidth_positive n (dyadicValue kp)
  have hAmplitude : p.gamma*((n : ℝ)*p.W) ≤ p.delta/16 :=
    (confidenceAmplitude_budget (dyadicValue kd) (gaussianCutoff n (dyadicValue kp))
      hp.tolerance_positive hp.gaussian_positive).2
  exact formationInput_conditioned hv.1 b
    ((requestedPrecision_ge_two n kd kp).trans hb)
    A G Ghat q p.sigma p.W p.gamma p.zeta p.nu p.delta p.t p.r
    hA hq hD (sqrtUpper64_lower n) hW (gamma_positive n kd kp hv)
    hp.sampling_positive.le hm.sampling_quarter hp.nu_positive
    hp.tolerance_positive (dyadicValue_lt_half kd hv.2.1) hG hSample
    hform hm.sampling_formation hm.formation_tolerance hm.formation_gap
    hAmplitude (dyadicRootUp_ge_one _ _) (gap_positive n kd kp) hRegular

end SchurFormal.ExplicitSchedule
