module

public import Schur.RoundedTrace
public import Schur.TraceProjector
public import Schur.TraceRank

/-! The printed projector and rank rows recover the actual projector rank.
The conclusion concerns the concrete rounded projector, trace and guarded scan. -/

public section

namespace SchurFormal.ComputedProjector

set_option backward.isDefEq.respectTransparency false

open MatrixNewton RoundedSum

theorem rank_precision_products (n m : ℕ) (hn : 1 ≤ n) (hmn : m ≤ n)
    (K q tau : ℝ) (hK : 1 ≤ K) (hq0 : 0 ≤ q) (htau0 : 0 ≤ tau)
    (hq : q ≤ 1 / (64 * (n : ℝ) * K)) (htau : tau ≤ 1 / (64 * (n : ℝ))) :
    q ≤ 1 / 4 ∧ 2 * q * K ≤ 1 / 32 ∧ (m : ℝ) * tau ≤ 1 / 64 := by
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmnR : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have hK0 : 0 ≤ K := by linarith
  have hqK0 := mul_nonneg hq0 hK0
  have hprod := (le_div_iff₀ (by positivity : 0 < 64 * (n : ℝ) * K)).mp hq
  have htprod := (le_div_iff₀ (by positivity : 0 < 64 * (n : ℝ))).mp htau
  have hqKn := mul_nonneg hqK0 (sub_nonneg.mpr hnR)
  have hqK := mul_nonneg hq0 (sub_nonneg.mpr hK)
  have htMN := mul_le_mul_of_nonneg_right hmnR htau0
  constructor
  · nlinarith
  constructor <;> nlinarith

theorem computed_trace_radius (b : ℕ) (hb : 2 ≤ b) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n)
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ)
    (Y : Matrix (Fin m) (Fin m) ℂ) (K q tau : ℝ)
    (hK : 1 ≤ K) (htau0 : 0 < tau) (htau1 : tau < 1)
    (hV : spectralNorm (V : Matrix (Fin m) (Fin m) ℂ) *
      spectralNorm ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ K)
    (hkernel : (2 : ℝ)^20 * (m : ℝ)^6 * roundingUnit b ≤ q)
    (hprojector : q ≤ tau / (4 * (K + 1)))
    (hrank : q ≤ 1 / (64 * (n : ℝ) * K)) (htau : tau ≤ 1 / (64 * (n : ℝ)))
    (hsign : spectralNorm (Y - referenceSign V lam) < tau / 2) :
    |roundedTrace b (roundedProjector b Y) - (projectorRangeRank V lam : ℝ)| ≤ 3 / 64 := by
  have hu := (roundingUnit_pos b).le
  have hq0 : 0 ≤ q := (by positivity : 0 ≤ (2 : ℝ)^20 * (m : ℝ)^6 * roundingUnit b).trans hkernel
  have hbud := rank_precision_products n m hn hmn K q tau hK hq0 htau0.le hrank htau
  have hp := roundedProjector_error b hb hm V lam Y K q tau hK htau0 htau1 hV hkernel hprojector hsign
  have hP := negativeProjector_norm_le V lam K hV
  have hPhat : spectralNorm (roundedProjector b Y) ≤ 2 * K := by
    have ht := spectralNorm_add_le (roundedProjector b Y - negativeProjector V lam) (negativeProjector V lam)
    have heq : roundedProjector b Y - negativeProjector V lam + negativeProjector V lam = roundedProjector b Y := by abel
    rw [heq] at ht
    linarith
  have hrnd : |roundedTrace b (roundedProjector b Y) - (roundedProjector b Y).trace.re| ≤ 1 / 32 := by
    have ht := roundedTrace_error_common_q b hb hm (roundedProjector b Y) q hkernel hbud.1
    have hw := mul_le_mul_of_nonneg_left hPhat hq0
    nlinarith [hbud.2.1]
  have hexact : |(roundedProjector b Y).trace.re - (projectorRangeRank V lam : ℝ)| ≤ 1 / 64 := by
    rw [← negativeProjector_trace_rank V lam]
    have ht := trace_real_difference_le (roundedProjector b Y) (negativeProjector V lam)
    have he : spectralNorm (roundedProjector b Y - negativeProjector V lam) ≤ tau := by linarith
    exact ht.trans ((mul_le_mul_of_nonneg_left he (Nat.cast_nonneg m)).trans hbud.2.2)
  have ht := norm_add_le
    (roundedTrace b (roundedProjector b Y) - (roundedProjector b Y).trace.re)
    ((roundedProjector b Y).trace.re - (projectorRangeRank V lam : ℝ))
  simp only [Real.norm_eq_abs, sub_add_sub_cancel] at ht
  linarith

theorem computed_trace_rank_correct (b : ℕ) (hb : 2 ≤ b) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) (hmn : m ≤ n)
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ)
    (Y : Matrix (Fin m) (Fin m) ℂ) (K q tau : ℝ)
    (hK : 1 ≤ K) (htau0 : 0 < tau) (htau1 : tau < 1)
    (hV : spectralNorm (V : Matrix (Fin m) (Fin m) ℂ) *
      spectralNorm ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ K)
    (hkernel : (2 : ℝ)^20 * (m : ℝ)^6 * roundingUnit b ≤ q)
    (hprojector : q ≤ tau / (4 * (K + 1)))
    (hrank : q ≤ 1 / (64 * (n : ℝ) * K)) (htau : tau ≤ 1 / (64 * (n : ℝ)))
    (hsign : spectralNorm (Y - referenceSign V lam) < tau / 2) :
    TraceRank.traceRank b m (roundedTrace b (roundedProjector b Y)) = some (projectorRangeRank V lam) := by
  apply TraceRank.traceRank_correct b hb m _ _ (projectorRangeRank_le V lam)
  exact (computed_trace_radius b hb hn hm hmn V lam Y K q tau hK htau0 htau1 hV
    hkernel hprojector hrank htau hsign).trans (by norm_num)

end SchurFormal.ComputedProjector
