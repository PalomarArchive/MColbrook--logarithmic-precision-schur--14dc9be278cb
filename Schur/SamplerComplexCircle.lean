module

public import Schur.SamplerTrigKernel
public import Mathlib.Tactic

/-! The complex unit-circle factor and its concrete rounded sine/cosine
approximation. Real Lipschitz bounds are applied globally to angles. -/

public section

namespace SchurFormal

@[expose] noncomputable def samplerCircle (θ : ℝ) : ℂ := ⟨Real.cos θ, Real.sin θ⟩

@[expose] noncomputable def samplerApproxCircle (b J : ℕ) (θ : ℝ) : ℂ :=
  ⟨samplerRoundedTrig b J θ 0, samplerRoundedTrig b J θ 1⟩

theorem samplerComplex_norm_le (a c : ℝ) : ‖(⟨a, c⟩ : ℂ)‖ ≤ |a| + |c| := by
  have hs : ‖(⟨a, c⟩ : ℂ)‖ ^ 2 = a ^ 2 + c ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply]
    ring
  nlinarith [norm_nonneg (⟨a, c⟩ : ℂ), sq_abs a, sq_abs c,
    abs_nonneg a, abs_nonneg c, mul_nonneg (abs_nonneg a) (abs_nonneg c)]

theorem samplerComplex_difference_norm_le (a c b d : ℝ) :
    ‖(⟨a, c⟩ : ℂ) - (⟨b, d⟩ : ℂ)‖ ≤ |a - b| + |c - d| := by
  exact samplerComplex_norm_le (a - b) (c - d)

theorem samplerCircle_norm (θ : ℝ) : ‖samplerCircle θ‖ = 1 := by
  have hs : ‖samplerCircle θ‖ ^ 2 = 1 := by
    simp only [samplerCircle, Complex.sq_norm, Complex.normSq_apply]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  nlinarith [norm_nonneg (samplerCircle θ)]

theorem samplerCircle_lipschitz (θ φ : ℝ) :
    ‖samplerCircle θ - samplerCircle φ‖ ≤ 2 * |θ - φ| := by
  have hs : |Real.sin θ - Real.sin φ| ≤ |θ - φ| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      Real.lipschitzWith_sin.dist_le_mul θ φ
  have hc : |Real.cos θ - Real.cos φ| ≤ |θ - φ| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      Real.lipschitzWith_cos.dist_le_mul θ φ
  exact (samplerComplex_difference_norm_le _ _ _ _).trans (by linarith)

theorem samplerApproxCircle_error (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (θ : ℝ)
    (hθ : qrRoundReal b θ = θ) (hangle : |θ| ≤ 7) (hJ : 32 ≤ J)
    (hsmall : (J : ℝ) * roundingUnit b ≤ 1 / 64) :
    ‖samplerApproxCircle b J θ - samplerCircle θ‖ ≤
      2 * (1048576 * ((J : ℝ) + 1) ^ 2 * roundingUnit b + (2 : ℝ) ^ (-(J : ℤ))) := by
  have hs := samplerRoundedTrig_sin_error b hb J θ hθ hangle hJ hsmall
  have hc := samplerRoundedTrig_cos_error b hb J θ hθ hangle hJ hsmall
  exact (samplerComplex_difference_norm_le _ _ _ _).trans (by linarith)

theorem samplerApproxCircle_norm (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (θ : ℝ)
    (hθ : qrRoundReal b θ = θ) (hangle : |θ| ≤ 7) (hJ : 32 ≤ J)
    (hsmall : (J : ℝ) * roundingUnit b ≤ 1 / 64) :
    ‖samplerApproxCircle b J θ‖ ≤
      1 + 2 * (1048576 * ((J : ℝ) + 1) ^ 2 * roundingUnit b + (2 : ℝ) ^ (-(J : ℤ))) := by
  have he := samplerApproxCircle_error b hb J θ hθ hangle hJ hsmall
  have ht := norm_add_le (samplerApproxCircle b J θ - samplerCircle θ) (samplerCircle θ)
  rw [sub_add_cancel, samplerCircle_norm] at ht
  linarith

end SchurFormal
