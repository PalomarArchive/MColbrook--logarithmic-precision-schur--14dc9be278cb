module
public import Schur.RequestedProcessBlocks
public import Schur.SubdivisionInvariant
public section
namespace SchurFormal.SubdivisionValue
open MatrixNewton ExplicitSchedule ControlGrowth GlobalSpectralInvariant
set_option backward.isDefEq.respectTransparency false

theorem requested_invariant_domain {n : ℕ} (kd kp b : ℕ)
    (hv : Valid n kd kp) (hb : requestedPrecision n kd kp ≤ b)
    (M0 : Matrix (Fin n) (Fin n) ℂ) (lam0 : Fin n→ℂ)
    (root : CellSubdivision.Cell) (k : ℕ) (s : State n)
    (hinv : SubdivisionInvariant M0 lam0 root
      ((2 : ℝ)^20*(n : ℝ)^6*roundingUnit b) (requestParameters n kd kp).d
      (requestParameters n kd kp).eta k s)
    (hk : k ≤ (requestParameters n kd kp).D) (hM0 : spectralNorm M0 ≤ 3/2) :
    spectralNorm s.S < 2 ∧ spectralNorm s.Q ≤ 2 := by
  let p := requestParameters n kd kp
  let q := (2 : ℝ)^20*(n : ℝ)^6*roundingUnit b
  have geom := requested_global_geometry n kd kp b hv hb
  have dom := valid_parameters_domain n kd kp hv
  have bud := requestedSubdivisionControls_budgets n kd kp n b hv hv.1 le_rfl hb
  have hkR : (k : ℝ) ≤ p.D := Nat.cast_le.mpr hk
  have hkd := mul_le_mul_of_nonneg_right hkR dom.local_positive.le
  have hkq := mul_le_mul_of_nonneg_right hkR bud.hq
  have hdhalf : p.delta < 1/2 := dyadicValue_lt_half kd hv.2.1
  apply numericState_domain hv.1 M0 q p.d k s hinv.numeric bud.hq hM0
  · linarith [geom.global_tolerance,geom.level_sum]
  · simp only [Nat.cast_mul,Nat.cast_ofNat]
    nlinarith [geom.total_rounding]

theorem requested_invariant_spectral_data {n : ℕ} (kd kp b : ℕ)
    (hv : Valid n kd kp) (hb : requestedPrecision n kd kp ≤ b)
    (V0 : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam0 : Fin n→ℂ)
    (root : CellSubdivision.Cell) (k : ℕ) (s : State n)
    (hinv : SubdivisionInvariant (similarDiagonal V0 lam0) lam0 root
      ((2 : ℝ)^20*(n : ℝ)^6*roundingUnit b) (requestParameters n kd kp).d
      (requestParameters n kd kp).eta k s)
    (hk : k ≤ (requestParameters n kd kp).D)
    (hV0 : spectralNorm (V0 : Matrix (Fin n) (Fin n) ℂ)*
      spectralNorm ((V0 : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ (requestParameters n kd kp).K0)
    (hgap0 : ∀ i j,i≠j → (requestParameters n kd kp).g0 ≤ ‖lam0 i-lam0 j‖) :
    ∃ (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n→ℂ),
      s.S=similarDiagonal V lam ∧
      spectralNorm (V : Matrix (Fin n) (Fin n) ℂ)*
        spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ 3*(requestParameters n kd kp).K0 ∧
      Function.Injective lam ∧
      (∀ i,‖lam i-lam0 i‖ ≤ (requestParameters n kd kp).eta/4) ∧
      (∀ i j,i≠j → (requestParameters n kd kp).g0/2 ≤ ‖lam i-lam j‖) := by
  let p := requestParameters n kd kp
  have geom := requested_global_geometry n kd kp b hv hb
  have dom := valid_parameters_domain n kd kp hv
  have hkR : (k : ℝ) ≤ p.D := Nat.cast_le.mpr hk
  have hkd := mul_le_mul_of_nonneg_right hkR dom.local_positive.le
  have hK0 : 1 ≤ p.K0 := by
    change 1 ≤ 3*p.t
    have ht : 1 ≤ p.t := dyadicRootUp_ge_one _ _
    linarith
  have hg : 0 < p.g0 := by change 0 < p.r/2; exact div_pos (gap_positive n kd kp) (by norm_num)
  have hmu : 0 ≤ p.mu := by
    have hDd : 0 ≤ (p.D : ℝ)*p.d := mul_nonneg (Nat.cast_nonneg _) dom.local_positive.le
    linarith [geom.level_sum]
  obtain ⟨W,F,hW,hS,hF,hQ⟩ := hinv.numeric
  exact global_spectral_data (by have hn := hv.1; omega) V0 lam0 W F s.S hW hS p.K0 p.g0 p.sigma p.mu p.eta
    hK0 hg geom.sigma_lower hmu geom.global_gap geom.global_margin hV0 hgap0
    (hF.trans (hkd.trans geom.level_sum))
end SchurFormal.SubdivisionValue
