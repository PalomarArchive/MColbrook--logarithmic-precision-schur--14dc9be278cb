module

public import Schur.SamplerComplexCircle
public import Mathlib.Tactic

/-! Final two rounded real products of the finite complex sampler. -/

public section
namespace SchurFormal

@[expose] noncomputable def samplerPolarProduct (b : ℕ) (r : ℝ) (z : ℂ) : ℂ :=
  roundComplex b ((r : ℂ) * z)

theorem samplerNorm_sub_triangle (x y z : ℂ) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
  have h := norm_add_le (x - y) (y - z)
  have he : (x - y) + (y - z) = x - z := by ring
  rwa [he] at h

theorem samplerPolarProduct_components (b : ℕ) (r : ℝ) (z : ℂ) :
    samplerPolarProduct b r z = ⟨qrRoundReal b (r * z.re), qrRoundReal b (r * z.im)⟩ := by
  apply Complex.ext <;> simp [samplerPolarProduct, roundComplex, qrRoundReal]

theorem samplerApproxCircle_reference_error (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (θ φ : ℝ)
    (hθ : qrRoundReal b θ = θ) (hangle : |θ| ≤ 7) (hJ : 32 ≤ J)
    (hsmall : (J : ℝ) * roundingUnit b ≤ 1 / 64) :
    ‖samplerApproxCircle b J θ - samplerCircle φ‖ ≤
      2 * (1048576 * ((J : ℝ) + 1) ^ 2 * roundingUnit b +
        (2 : ℝ) ^ (-(J : ℤ)) + |θ - φ|) := by
  have h1 := samplerApproxCircle_error b hb J θ hθ hangle hJ hsmall
  have h2 := samplerCircle_lipschitz θ φ
  have ht := samplerNorm_sub_triangle (samplerApproxCircle b J θ) (samplerCircle θ) (samplerCircle φ)
  linarith

theorem samplerPolarProduct_error (b : ℕ) (hb : 2 ≤ b) (r R H Er Ec : ℝ) (z w : ℂ)
    (hH : 0 ≤ H) (hEr : 0 ≤ Er) (hEc : 0 ≤ Ec)
    (hr : |r| ≤ 2 * H) (hR : |R| ≤ H) (hz : ‖z‖ ≤ 3)
    (her : |r - R| ≤ Er) (hec : ‖z - w‖ ≤ Ec) :
    ‖samplerPolarProduct b r z - (R : ℂ) * w‖ ≤
      6 * H * roundingUnit b + 3 * Er + H * Ec := by
  have hu := (roundingUnit_pos b).le
  have hprod : ‖(r : ℂ) * z‖ ≤ 6 * H := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h := mul_le_mul hr hz (norm_nonneg z) (by positivity : (0 : ℝ) ≤ 2 * H)
    nlinarith
  have hround : ‖samplerPolarProduct b r z - (r : ℂ) * z‖ ≤ 6 * H * roundingUnit b := by
    exact (roundComplex_error b hb _).trans (by
      have h := mul_le_mul_of_nonneg_left hprod hu
      nlinarith)
  have hid : (r : ℂ) * z - (R : ℂ) * w =
      ((r - R : ℝ) : ℂ) * z + (R : ℂ) * (z - w) := by push_cast; ring
  have h1 : ‖((r - R : ℝ) : ℂ) * z‖ ≤ 3 * Er := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h := mul_le_mul her hz (norm_nonneg z) hEr
    nlinarith
  have h2 : ‖(R : ℂ) * (z - w)‖ ≤ H * Ec := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hR hec (norm_nonneg _) hH
  have hdiff : ‖(r : ℂ) * z - (R : ℂ) * w‖ ≤ 3 * Er + H * Ec := by
    rw [hid]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  exact (samplerNorm_sub_triangle (samplerPolarProduct b r z) ((r : ℂ) * z) ((R : ℂ) * w)).trans
    (by linarith)

end SchurFormal
