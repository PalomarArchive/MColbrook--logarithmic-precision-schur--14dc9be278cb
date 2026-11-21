module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Full column rank and the deterministic principal-angle estimate for a
perturbed range product. The lower singular-value hypothesis is expressed
as its exact Euclidean lower norm bound. -/

public section

namespace SchurFormal

set_option backward.isDefEq.respectTransparency false

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

theorem perturbedMap_lower_bound (Y Δ : E →L[ℂ] F) (s ε : ℝ)
    (hY : ∀ x, s * ‖x‖ ≤ ‖Y x‖) (hΔ : ‖Δ‖ ≤ ε) (x : E) :
    (s - ε) * ‖x‖ ≤ ‖(Y + Δ) x‖ := by
  have htri : ‖Y x‖ ≤ ‖(Y + Δ) x‖ + ‖Δ x‖ := by
    calc
      _ = ‖(Y + Δ) x - Δ x‖ := by simp
      _ ≤ _ := norm_sub_le _ _
  have hlocal : ‖Δ x‖ ≤ ε * ‖x‖ :=
    (Δ.le_opNorm x).trans (mul_le_mul_of_nonneg_right hΔ (norm_nonneg x))
  nlinarith [hY x]

theorem perturbedMap_injective (Y Δ : E →L[ℂ] F) (s ε : ℝ) (hεs : ε < s)
    (hY : ∀ x, s * ‖x‖ ≤ ‖Y x‖) (hΔ : ‖Δ‖ ≤ ε) : Function.Injective (Y + Δ) := by
  intro x y hxy
  have ht := perturbedMap_lower_bound Y Δ s ε hY hΔ (x - y)
  rw [map_sub, hxy, sub_self, norm_zero] at ht
  have hn : ‖x - y‖ = 0 := by
    have hp : 0 < s - ε := sub_pos.mpr hεs
    nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

theorem perturbedRange_contraction_bound {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (Y Δ : E →L[ℂ] F) (T : F →L[ℂ] G) (s ε : ℝ) (hε : 0 ≤ ε) (hεs : ε < s)
    (hY : ∀ x, s * ‖x‖ ≤ ‖Y x‖) (hΔ : ‖Δ‖ ≤ ε)
    (hT : ∀ v, ‖T v‖ ≤ ‖v‖) (hTY : ∀ x, T (Y x) = 0)
    (v : F) (hv : v ∈ (Y + Δ).range) : ‖T v‖ ≤ ε / (s - ε) * ‖v‖ := by
  obtain ⟨x, hx⟩ := hv
  change (Y + Δ) x = v at hx
  rw [← hx]
  have hcoeff : ‖x‖ ≤ ‖(Y + Δ) x‖ / (s - ε) := by
    apply (le_div_iff₀ (sub_pos.mpr hεs)).mpr
    nlinarith [perturbedMap_lower_bound Y Δ s ε hY hΔ x]
  have hTx : T ((Y + Δ) x) = T (Δ x) := by
    rw [ContinuousLinearMap.add_apply, map_add, hTY, zero_add]
  calc
    _ = ‖T (Δ x)‖ := by rw [hTx]
    _ ≤ ‖Δ x‖ := hT _
    _ ≤ ε * ‖x‖ := (Δ.le_opNorm x).trans (mul_le_mul_of_nonneg_right hΔ (norm_nonneg x))
    _ ≤ ε * (‖(Y + Δ) x‖ / (s - ε)) := mul_le_mul_of_nonneg_left hcoeff hε
    _ = _ := by ring

/-- Projection onto the orthogonal complement of the exact range bounds
the largest sine of the angle from the perturbed range. -/
theorem perturbedRange_projection_bound [FiniteDimensional ℂ E]
    (Y Δ : E →L[ℂ] F) (s ε : ℝ) (hε : 0 ≤ ε) (hεs : ε < s)
    (hY : ∀ x, s * ‖x‖ ≤ ‖Y x‖) (hΔ : ‖Δ‖ ≤ ε)
    (v : F) (hv : v ∈ (Y + Δ).range) :
    ‖Y.rangeᗮ.starProjection v‖ ≤ ε / (s - ε) * ‖v‖ := by
  apply perturbedRange_contraction_bound Y Δ Y.rangeᗮ.starProjection s ε hε hεs hY hΔ
    (fun w => Y.rangeᗮ.norm_starProjection_apply_le w) ?_ v hv
  intro x
  have hy : Y x ∈ Y.range := ⟨x, rfl⟩
  have ho : Y x ∈ Y.rangeᗮᗮ := Y.range.le_orthogonal_orthogonal hy
  have hz : Y.rangeᗮ.orthogonalProjectionOnto (Y x) = 0 :=
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mpr ho
  change ((Y.rangeᗮ.orthogonalProjectionOnto (Y x)) : F) = 0
  simpa using congrArg (fun w : Y.rangeᗮ => (w : F)) hz

theorem rangeAngle_budget (s d ε : ℝ) (hs : 0 < s) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hε : 0 ≤ ε) (hbudget : ε ≤ s * d / 64) :
    ε < s / 2 ∧ ε / (s - ε) ≤ d / 32 := by
  have hscaled : 64 * ε ≤ s * d := by nlinarith
  have hsd : s * d ≤ s := by nlinarith
  have hεs : ε < s / 2 := by nlinarith
  refine ⟨hεs, ?_⟩
  apply (div_le_iff₀ (by linarith : 0 < s - ε)).mpr
  have hde : d * ε ≤ ε := by nlinarith
  nlinarith

theorem rangeExtraction_projection_bound [FiniteDimensional ℂ E]
    (Y Δ : E →L[ℂ] F) (s d ε : ℝ) (hs : 0 < s) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hε : 0 ≤ ε) (hbudget : ε ≤ s * d / 64)
    (hY : ∀ x, s * ‖x‖ ≤ ‖Y x‖) (hΔ : ‖Δ‖ ≤ ε) :
    Function.Injective (Y + Δ) ∧
      ∀ v ∈ (Y + Δ).range, ‖Y.rangeᗮ.starProjection v‖ ≤ (d / 32) * ‖v‖ := by
  obtain ⟨hεhalf, hratio⟩ := rangeAngle_budget s d ε hs hd hd1 hε hbudget
  have hεs : ε < s := by linarith
  refine ⟨perturbedMap_injective Y Δ s ε hεs hY hΔ, ?_⟩
  intro v hv
  exact (perturbedRange_projection_bound Y Δ s ε hε hεs hY hΔ v hv).trans
    (mul_le_mul_of_nonneg_right hratio (norm_nonneg v))

theorem rangeExtraction_frame_projection_norm [FiniteDimensional ℂ E]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (Y Δ : E →L[ℂ] F) (s d ε : ℝ) (hs : 0 < s) (hd : 0 ≤ d) (hd1 : d ≤ 1)
    (hε : 0 ≤ ε) (hbudget : ε ≤ s * d / 64)
    (hY : ∀ x, s * ‖x‖ ≤ ‖Y x‖) (hΔ : ‖Δ‖ ≤ ε)
    (U : G →ₗᵢ[ℂ] F) (hU : ∀ x, U x ∈ (Y + Δ).range) :
    ‖Y.rangeᗮ.starProjection.comp U.toContinuousLinearMap‖ ≤ d / 32 := by
  apply ContinuousLinearMap.opNorm_le_bound
    (Y.rangeᗮ.starProjection.comp U.toContinuousLinearMap) (by positivity)
  intro x
  change ‖Y.rangeᗮ.starProjection (U x)‖ ≤ d / 32 * ‖x‖
  have ht := (rangeExtraction_projection_bound Y Δ s d ε hs hd hd1 hε hbudget hY hΔ).2
    (U x) (hU x)
  simpa only [U.norm_map] using ht

end SchurFormal
