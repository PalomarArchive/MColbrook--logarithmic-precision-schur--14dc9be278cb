module

public import Schur.PrecisionSchedule
public import Schur.ScheduleBase

public section
namespace SchurFormal.ExplicitSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

structure Parameters extends PrecisionSchedule.Data where
  beta : ℝ
  t : ℝ
  r : ℝ
  K0 : ℝ
  g0 : ℝ
  gridStep : ℝ
  eta : ℝ
  mu : ℝ
  s : ℝ
  jstar : ℕ

@[expose] noncomputable def parameters (n : ℕ) (delta p sigma : ℝ) : Parameters :=
  let beta := p / 8
  let ell := confidenceEll n beta
  let W := (cutoffWidth n p : ℝ)
  let VG := gaussianCutoff n p
  let gamma := confidenceAmplitude delta VG
  let t := confidenceCondition n gamma beta
  let r := confidenceGap n gamma beta
  let K0 := 3 * t
  let g0 := r / 2
  let nu := min (delta / 48) (r / (32 * sigma * t))
  let H := gridDepth r
  let D := 2 * H
  let h := 8 * (2 : ℝ) ^ (-(H : ℤ))
  let K := 3 * (n : ℝ) * K0
  let eta := h * beta / (8 * (n : ℝ))
  let mG := Nat.ceil (Real.log (8 * (n : ℝ) / beta) / Real.log 2)
  let mu := min (delta / 12) (min (g0 / (32 * sigma * K0)) (eta / (4 * K0)))
  let d := min (mu / (D : ℝ)) (eta / (16 * (n : ℝ) * K))
  let s := confidenceRange n beta
  let epsilon := s * d / 64
  let tau := min (1 / (16 * (n : ℝ))) (epsilon / (4 * VG))
  let zeta := min (1 / 4) (min (epsilon / (16 * K * (n : ℝ))) (nu / (8 * gamma * sigma)))
  let a := dyadicValue ell
  let mU := Nat.ceil (Real.log (64 / (zeta * a ^ 2)) / Real.log 2)
  let J := 32 + Nat.ceil (Real.log ((2 : ℝ) ^ 16 * ((ell : ℝ) + 1) / (zeta * a)) / Real.log 2)
  let B := 162 / eta
  let jstar := Nat.ceil (Real.log (8 * K / tau) / Real.log 2)
  let N := Nat.ceil (Real.log (B * (jstar : ℝ)) / Real.log 2)
  { n := n, D := D, N := N, J := J, ell := ell, mU := mU, H := H, mG := mG,
    sigma := sigma, nu := nu, gamma := gamma, W := W, epsilon := epsilon,
    K := K, VG := VG, d := d, delta := delta, tau := tau, B := B, zeta := zeta,
    beta := beta, t := t, r := r, K0 := K0, g0 := g0, gridStep := h,
    eta := eta, mu := mu, s := s, jstar := jstar }

theorem parameters_domain (n : ℕ) (hn : 0 < n) (delta p sigma : ℝ)
    (hdelta : 0 < delta) (hdelta1 : delta < 1 / 2)
    (hp : 0 < p) (hp1 : p < 1 / 2) (hsigma : 0 < sigma) :
    PrecisionSchedule.Domain (parameters n delta p sigma).toData := by
  let beta := p / 8
  let VG := gaussianCutoff n p
  let gamma := confidenceAmplitude delta VG
  let t := confidenceCondition n gamma beta
  let r := confidenceGap n gamma beta
  let K0 := 3 * t
  let g0 := r / 2
  let nu := min (delta / 48) (r / (32 * sigma * t))
  let H := gridDepth r
  let D := 2 * H
  let h := 8 * (2 : ℝ) ^ (-(H : ℤ))
  let K := 3 * (n : ℝ) * K0
  let eta := h * beta / (8 * (n : ℝ))
  let mu := min (delta / 12) (min (g0 / (32 * sigma * K0)) (eta / (4 * K0)))
  let d := min (mu / (D : ℝ)) (eta / (16 * (n : ℝ) * K))
  let s := confidenceRange n beta
  let epsilon := s * d / 64
  let tau := min (1 / (16 * (n : ℝ))) (epsilon / (4 * VG))
  let zeta := min (1 / 4) (min (epsilon / (16 * K * (n : ℝ))) (nu / (8 * gamma * sigma)))
  have hnR : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hbeta : 0 < beta := by dsimp [beta]; positivity
  have hbeta1 : beta ≤ 1 := by dsimp [beta]; linarith
  have hVG : 0 < VG := by
    have hbound := gaussianCutoff_ge_one n hn p
    dsimp [VG]
    linarith
  have hW : 0 ≤ (cutoffWidth n p : ℝ) := Nat.cast_nonneg _
  obtain ⟨hgamma, hgamma1⟩ := amplitude_domain n hn delta p hdelta hdelta1
  change 0 < gamma at hgamma
  change gamma ≤ 1 at hgamma1
  have ht : 0 < t := dyadicRootUp_pos _ _
  obtain ⟨hr, hr1⟩ := confidenceGap_domain n hn gamma beta hgamma hgamma1 hbeta hbeta1
  change 0 < r at hr
  change r ≤ 1 at hr1
  have hH : 0 < H := gridDepth_positive r hr hr1
  have hD : 0 < D := Nat.mul_pos (by norm_num) hH
  have hDR : 0 < (D : ℝ) := Nat.cast_pos.mpr hD
  have hK0 : 0 < K0 := by dsimp [K0]; positivity
  have hg0 : 0 < g0 := by dsimp [g0]; positivity
  have hnu : 0 < nu := by dsimp [nu]; positivity
  have hh : 0 < h := by dsimp [h]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  have heta : 0 < eta := by dsimp [eta]; positivity
  have hmu : 0 < mu := by dsimp [mu]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hs : 0 < s := dyadicRootDown_pos _ _
  have heps : 0 < epsilon := by dsimp [epsilon]; positivity
  have htau : 0 < tau := by dsimp [tau]; positivity
  have hzeta : 0 < zeta := by dsimp [zeta]; positivity
  constructor
  · exact hn
  · exact hD
  · exact hsigma
  · exact hnu
  · exact hgamma.le
  · exact hW
  · exact heps
  · exact hK
  · exact hVG
  · exact hd
  · exact hdelta
  · exact htau
  · change 0 < 162 / eta
    positivity
  · exact hzeta

end SchurFormal.ExplicitSchedule
