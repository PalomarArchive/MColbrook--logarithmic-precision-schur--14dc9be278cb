module
public import Schur.MatrixInexactNewton
public import Schur.QRChecked
public import Schur.InitialShift
public section
namespace SchurFormal.ActualSignIteration
set_option backward.isDefEq.respectTransparency false
open MatrixNewton MatrixNewtonHFC

theorem actual_step_near_reference (b : ℕ) (hb : 2 ≤ b) {m : ℕ} (hm : 0 < m)
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ) (R0 a K q : ℝ)
    (hR : 1 ≤ R0) (ha : 0 < a) (ha1 : a ≤ 1) (hK : 1 ≤ K)
    (hlamNorm : ∀ i, ‖lam i‖ ≤ R0) (hlamRe : ∀ i, a ≤ |(lam i).re|)
    (hV : spectralNorm (V : Matrix (Fin m) (Fin m) ℂ) *
      spectralNorm ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ K)
    (hkernel : (2 : ℝ)^20 * (m : ℝ)^6 * roundingUnit b ≤ q)
    (hinverse : q*(K*scalarOrbitBound R0 a)^2 ≤ 1/16)
    (j : ℕ) (Y : Matrix (Fin m) (Fin m) ℂ)
    (hnear : spectralNorm (Y-(matrixNewton^[j]) (similarDiagonal V lam)) ≤
      1/(4*K*scalarOrbitBound R0 a)) :
    IsUnit Y ∧ spectralNorm Y ≤ 2*(K*scalarOrbitBound R0 a) ∧
      spectralNorm Y⁻¹ ≤ 2*(K*scalarOrbitBound R0 a) ∧
      spectralNorm (roundedNewtonStep b Y-matrixNewton Y) ≤ q*(K*scalarOrbitBound R0 a)^3 ∧
      inverseQRChecked b Y=some (inverseQR b Y) := by
  let B := scalarOrbitBound R0 a
  have hu := (roundingUnit_pos b).le
  have hB4 : 4 ≤ B := scalarOrbitBound_ge_four R0 a hR ha ha1
  have hR1 : 1 ≤ K*B := by nlinarith
  have hX := matrixNewton_iterate_isUnit V lam R0 a hR ha ha1 hlamNorm hlamRe j
  have hnorms := matrixNewton_iterate_norms V lam R0 a K hR ha ha1 hlamNorm hlamRe hV j
  have hnear' : spectralNorm (Y-(matrixNewton^[j]) (similarDiagonal V lam)) ≤ 1/(4*(K*B)) := by
    convert hnear using 1 <;> ring
  obtain ⟨hY,hYn,hYi⟩ := matrix_nearby_norm_and_inverse_bounds hm
    ((matrixNewton^[j]) (similarDiagonal V lam)) Y (K*B) hR1 hX hnorms.1 hnorms.2 hnear'
  have hq0 : 0 ≤ q := (by positivity : 0 ≤ (2 : ℝ)^20*(m : ℝ)^6*roundingUnit b).trans hkernel
  have hkappa : spectralNorm Y*spectralNorm Y⁻¹ ≤ 4*(K*B)^2 := by
    have ht := mul_le_mul hYn hYi (spectralNorm_nonneg _) (by positivity : 0 ≤ 2*(K*B))
    nlinarith
  have hksmall : (2 : ℝ)^20*(m : ℝ)^6*roundingUnit b*
      (spectralNorm Y*spectralNorm Y⁻¹) ≤ 1/4 := by
    have ht := mul_le_mul hkernel hkappa
      (mul_nonneg (spectralNorm_nonneg Y) (spectralNorm_nonneg Y⁻¹)) hq0
    nlinarith
  refine ⟨hY,hYn,hYi,?_,inverseQRChecked_eq b hb (by omega) Y hY hksmall⟩
  exact roundedNewtonStep_error b hb (by omega) Y hY (K*B) q hR1 hkernel hinverse hYn hYi

theorem actual_sign_prescribed_count (b : ℕ) (hb : 2 ≤ b) {m : ℕ} (hm : 0 < m)
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ) (R0 a K tau q : ℝ)
    (hR : 1 ≤ R0) (ha : 0 < a) (ha1 : a ≤ 1) (hK : 1 ≤ K)
    (htau : 0 < tau) (htau1 : tau < 1)
    (hlamNorm : ∀ i, ‖lam i‖ ≤ R0) (hlamRe : ∀ i, a ≤ |(lam i).re|)
    (hV : spectralNorm (V : Matrix (Fin m) (Fin m) ℂ) *
      spectralNorm ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ K)
    (hkernel : (2 : ℝ)^20 * (m : ℝ)^6 * roundingUnit b ≤ q)
    (hinverse : q ≤ 1/(16*(K*scalarOrbitBound R0 a)^2))
    (hstable : q ≤ 1/((2 : ℝ)^31*
      ((scalarSignCountN (scalarOrbitBound R0 a) (scalarSignCountJ K tau) : ℝ)+1)*
      K^8*(scalarOrbitBound R0 a)^16))
    (haccurate : q ≤ tau/((2 : ℝ)^16*
      ((scalarSignCountN (scalarOrbitBound R0 a) (scalarSignCountJ K tau) : ℝ)+1)*
      K^5*(scalarOrbitBound R0 a)^9))
    (Y0 : Matrix (Fin m) (Fin m) ℂ)
    (h0 : spectralNorm (Y0-similarDiagonal V lam) ≤ q*(K*scalarOrbitBound R0 a)^3) :
    IsUnit ((roundedNewtonStep b)^[scalarSignCountN (scalarOrbitBound R0 a) (scalarSignCountJ K tau)] Y0) ∧
      spectralNorm
        ((roundedNewtonStep b)^[scalarSignCountN (scalarOrbitBound R0 a) (scalarSignCountJ K tau)] Y0-
          referenceSign V lam) < tau/2 := by
  have hB : 0 < scalarOrbitBound R0 a := scalarOrbitBound_pos R0 a hR ha
  have hu := (roundingUnit_pos b).le
  have hq0 : 0 ≤ q := (by positivity : 0 ≤ (2 : ℝ)^20*(m : ℝ)^6*roundingUnit b).trans hkernel
  have hi : q*(K*scalarOrbitBound R0 a)^2 ≤ 1/16 := by
    have ht := (le_div_iff₀ (by positivity : 0 < 16*(K*scalarOrbitBound R0 a)^2)).mp hinverse
    nlinarith
  apply matrixNewton_inexact_prescribed_count hm V lam R0 a K tau q hR ha ha1 hK
    htau htau1 hq0 hlamNorm hlamRe hV (fun k => (roundedNewtonStep b)^[k] Y0)
    hstable haccurate h0
  intro k hk hY hnear
  have h := actual_step_near_reference b hb hm V lam R0 a K q hR ha ha1 hK
    hlamNorm hlamRe hV hkernel hi k ((roundedNewtonStep b)^[k] Y0) hnear
  simpa only [Function.iterate_succ_apply'] using h.2.2.2.1


theorem accumulated_error_in_ball (N j : ℕ) (L e rho : ℝ) (hL : 1 ≤ L)
    (he : 0 ≤ e) (hsmall : e ≤ rho/(4*((N : ℝ)+1)*L^2)) (hj : j ≤ N) :
    ((j : ℝ)+1)*L*e ≤ rho := by
  have hL0 : 0 < L := by linarith
  have hbudget := (le_div_iff₀ (by positivity : 0 < 4*((N : ℝ)+1)*L^2)).mp hsmall
  have hcast : (j : ℝ)+1 ≤ (N : ℝ)+1 := by exact_mod_cast Nat.succ_le_succ hj
  have hprod := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hcast hL0.le) he
  have hNprod : 0 ≤ ((N : ℝ)+1)*L*e := by positivity
  have hscale := mul_le_mul_of_nonneg_right hL hNprod
  nlinarith

theorem actual_sign_prefixes (b : ℕ) (hb : 2 ≤ b) {m : ℕ} (hm : 0 < m)
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ) (R0 a K q : ℝ)
    (hR : 1 ≤ R0) (ha : 0 < a) (ha1 : a ≤ 1) (hK : 1 ≤ K)
    (hlamNorm : ∀ i, ‖lam i‖ ≤ R0) (hlamRe : ∀ i, a ≤ |(lam i).re|)
    (hV : spectralNorm (V : Matrix (Fin m) (Fin m) ℂ) *
      spectralNorm ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ K)
    (hkernel : (2 : ℝ)^20 * (m : ℝ)^6 * roundingUnit b ≤ q)
    (hinverse : q ≤ 1/(16*(K*scalarOrbitBound R0 a)^2))
    (N : ℕ) (hstable : q ≤ 1/((2 : ℝ)^31*((N : ℝ)+1)*
      K^8*(scalarOrbitBound R0 a)^16))
    (Y0 : Matrix (Fin m) (Fin m) ℂ)
    (h0 : spectralNorm (Y0-similarDiagonal V lam) ≤ q*(K*scalarOrbitBound R0 a)^3) :
    ∀ j, j ≤ N →
      IsUnit ((roundedNewtonStep b)^[j] Y0) ∧
      spectralNorm ((roundedNewtonStep b)^[j] Y0) ≤ 2*(K*scalarOrbitBound R0 a) ∧
      spectralNorm (((roundedNewtonStep b)^[j] Y0)⁻¹) ≤ 2*(K*scalarOrbitBound R0 a) ∧
      inverseQRChecked b ((roundedNewtonStep b)^[j] Y0)=
        some (inverseQR b ((roundedNewtonStep b)^[j] Y0)) := by
  let B := scalarOrbitBound R0 a
  let L := 4096*K^2*B^6
  let e := q*(K*B)^3
  let rho := 1/(4*K*B)
  have hB : 0 < B := scalarOrbitBound_pos R0 a hR ha
  have hB4 : 4 ≤ B := scalarOrbitBound_ge_four R0 a hR ha ha1
  have hu := (roundingUnit_pos b).le
  have hq0 : 0 ≤ q := (by positivity : 0 ≤ (2 : ℝ)^20*(m : ℝ)^6*roundingUnit b).trans hkernel
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hL : 1 ≤ L := signLipschitz_ge_one K B hK (by linarith)
  have hsmall := signStabilityBudget N q K B (by linarith) hB hstable
  have hi : q*(K*B)^2 ≤ 1/16 := by
    have ht := (le_div_iff₀ (by positivity : 0 < 16*(K*B)^2)).mp hinverse
    nlinarith
  have hstep : ∀ k, k < N → IsUnit ((roundedNewtonStep b)^[k] Y0) →
      spectralNorm ((roundedNewtonStep b)^[k] Y0 -
        (matrixNewton^[k]) (similarDiagonal V lam)) ≤ rho →
      spectralNorm ((roundedNewtonStep b)^[k+1] Y0 -
        matrixNewton ((roundedNewtonStep b)^[k] Y0)) ≤ e := by
    intro k hk hY hnear
    have h := actual_step_near_reference b hb hm V lam R0 a K q hR ha ha1 hK
      hlamNorm hlamRe hV hkernel hi k ((roundedNewtonStep b)^[k] Y0) hnear
    simpa only [Function.iterate_succ_apply'] using h.2.2.2.1
  have hdomain := matrixNewton_inexact_domain_induction hm V lam R0 a K hR ha ha1 hK
    hlamNorm hlamRe hV (fun k => (roundedNewtonStep b)^[k] Y0) N e he hsmall h0 hstep
  intro j hj
  obtain ⟨hunit,herr⟩ := hdomain j hj
  have hball : spectralNorm ((roundedNewtonStep b)^[j] Y0 -
      (matrixNewton^[j]) (similarDiagonal V lam)) ≤ rho :=
    herr.trans (accumulated_error_in_ball N j L e rho hL he hsmall hj)
  have h := actual_step_near_reference b hb hm V lam R0 a K q hR ha ha1 hK
    hlamNorm hlamRe hV hkernel hi j ((roundedNewtonStep b)^[j] Y0) hball
  exact ⟨hunit,h.2.1,h.2.2.1,h.2.2.2.2⟩

end SchurFormal.ActualSignIteration
