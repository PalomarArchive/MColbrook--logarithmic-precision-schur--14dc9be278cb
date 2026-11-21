module

public import Schur.SamplerPolarProduct
public import Schur.SamplerRadius
public import Schur.SamplerAngle
public import Schur.SamplerEntryLedger
public import Mathlib.Tactic

/-! Entrywise composition of the concrete finite sampler primitives. -/

public section
namespace SchurFormal

@[expose] noncomputable def samplerFiniteEntry (b J : ℕ) (v : ℝ) (e : ℤ) (angular : ℝ) : ℂ :=
  samplerPolarProduct b (samplerRadius b J v e)
    (samplerApproxCircle b J (samplerAngle b J angular))

@[expose] noncomputable def samplerIdealEndpoint (v : ℝ) (e : ℤ) (angular : ℝ) : ℂ :=
  (Real.sqrt (-Real.log (v * (2 : ℝ) ^ e)) : ℂ) * samplerCircle (2 * Real.pi * angular)

theorem samplerFiniteEntry_arithmetic (b : ℕ) (hb : 2 ≤ b) (J : ℕ) (hJ : 32 ≤ J)
    (v : ℝ) (e : ℤ) (angular ell a : ℝ)
    (hell : 0 ≤ ell) (ha : 0 < a) (ha1 : a ≤ 1 / 4)
    (he : |(e : ℝ)| ≤ ell) (hv : 1 ≤ v) (hv2 : v ≤ 2)
    (hang0 : 0 ≤ angular) (hang1 : angular ≤ 1)
    (hu : roundingUnit b ≤ 1 / 64)
    (hsmall : (J : ℝ) * roundingUnit b ≤ 1 / 64)
    (hsmall2 : (J : ℝ) ^ 2 * roundingUnit b ≤ 1 / 64)
    (hTlo : 2 * a ≤ -Real.log (v * (2 : ℝ) ^ e))
    (hThi : -Real.log (v * (2 : ℝ) ^ e) ≤ ell)
    (hlog : 128 * (ell + 1) * ((J : ℝ) + 1) ^ 2 * roundingUnit b +
      (ell + 1) * (1 / 9 : ℝ) ^ J ≤ a / 4)
    (hpi : 4096 * ((J : ℝ) + 1) ^ 2 * roundingUnit b + 20 * (1 / 25 : ℝ) ^ J ≤ 1 / 8)
    (htrig : 1048576 * ((J : ℝ) + 1) ^ 2 * roundingUnit b + (2 : ℝ) ^ (-(J : ℤ)) ≤ 1) :
    0 < -samplerRangeLog b J v e ∧
      ‖samplerFiniteEntry b J v e angular - samplerIdealEndpoint v e angular‖ ≤
        (2 : ℝ) ^ 24 * (ell + 1) ^ 2 * ((J : ℝ) + 1) ^ 2 * roundingUnit b / a +
          256 * (ell + 1) * (2 : ℝ) ^ (-(J : ℤ)) / a := by
  let u := roundingUnit b
  let H := ell + 1
  let L := 128 * H * ((J : ℝ) + 1) ^ 2 * u + H * (1 / 9 : ℝ) ^ J
  let P := 4096 * ((J : ℝ) + 1) ^ 2 * u + 20 * (1 / 25 : ℝ) ^ J
  let T := 1048576 * ((J : ℝ) + 1) ^ 2 * u + (2 : ℝ) ^ (-(J : ℤ))
  let A := 7 * u + 2 * P
  let Er := u * H + L / a
  let Ec := 2 * (T + A)
  let r := samplerRadius b J v e
  let R := Real.sqrt (-Real.log (v * (2 : ℝ) ^ e))
  let θ := samplerAngle b J angular
  let φ := 2 * Real.pi * angular
  let z := samplerApproxCircle b J θ
  have hu0 : 0 ≤ u := (roundingUnit_pos b).le
  have hH : 0 ≤ H := by dsimp [H]; linarith
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hEr : 0 ≤ Er := by dsimp [Er]; positivity
  have hEc : 0 ≤ Ec := by dsimp [Ec, A]; positivity
  obtain ⟨hguard, hr, hR, her⟩ := samplerRadius_bounds b hb J v e ell a hell ha ha1 he
    hv hv2 hu hsmall hsmall2 hTlo hThi hlog
  obtain ⟨hθ, heθ⟩ := samplerAngle_bounds b hb J angular hang0 hang1 hu hsmall hsmall2 hpi
  have hstored := samplerAngle_stored b hb J angular
  have hnz : ‖z‖ ≤ 3 := by
    have h := samplerApproxCircle_norm b hb J θ hstored hθ hJ hsmall
    dsimp [z]
    change ‖samplerApproxCircle b J θ‖ ≤ 1 + 2 * T at h
    change T ≤ 1 at htrig
    linarith
  have hez : ‖z - samplerCircle φ‖ ≤ Ec := by
    have h := samplerApproxCircle_reference_error b hb J θ φ hstored hθ hJ hsmall
    change |θ - φ| ≤ A at heθ
    change ‖z - samplerCircle φ‖ ≤ 2 * (T + |θ - φ|) at h
    change ‖z - samplerCircle φ‖ ≤ 2 * (T + A)
    linarith
  have hRn : |R| ≤ H := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hR
  have hp := samplerPolarProduct_error b hb r R H Er Ec z (samplerCircle φ)
    hH hEr hEc hr hRn hnz her hez
  have hid : 6 * H * u + 3 * Er + H * Ec =
      9 * H * u + 3 * L / a + 2 * H * T + 2 * H * A := by dsimp [Er, Ec]; ring
  change ‖samplerFiniteEntry b J v e angular - samplerIdealEndpoint v e angular‖ ≤
    6 * H * u + 3 * Er + H * Ec at hp
  rw [hid] at hp
  refine ⟨hguard, hp.trans ?_⟩
  exact samplerEntry_ledger u H a J hu0 (by dsimp [H]; linarith) ha (by linarith)

end SchurFormal
