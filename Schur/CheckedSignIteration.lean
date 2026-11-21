module
public import Schur.ActualSignIteration
public import Schur.MagnitudeGuard
public section
namespace SchurFormal.ActualSignIteration
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open MatrixNewton

@[expose] noncomputable def guardedInverseQR (b : ℕ) {m : ℕ} (R : ℝ)
    (Y : Matrix (Fin m) (Fin m) ℂ) : Option (Matrix (Fin m) (Fin m) ℂ) := do
  let X ← inverseQRChecked b Y
  let _ ← guardedMatrix R (qrHouseholderQ b Y)
  let _ ← guardedMatrix R (qrHouseholderR b Y)
  guardedMatrix R X

@[expose] noncomputable def checkedNewtonStep (b : ℕ) {m : ℕ} (R : ℝ)
    (Y : Matrix (Fin m) (Fin m) ℂ) : Option (Matrix (Fin m) (Fin m) ℂ) := do
  let X ← guardedInverseQR b R Y
  guardedMatrix R (roundMatrix b ((1/2 : ℂ) • roundedMatrixAdd b Y X))

@[expose] noncomputable def checkedNewtonOrbit (b : ℕ) {m : ℕ} (R : ℝ)
    (Y0 : Matrix (Fin m) (Fin m) ℂ) : ℕ → Option (Matrix (Fin m) (Fin m) ℂ)
  | 0 => guardedMatrix R Y0
  | j+1 => (checkedNewtonOrbit b R Y0 j).bind (checkedNewtonStep b R)

theorem guardedInverseQR_eq (b : ℕ) {m : ℕ} (R : ℝ)
    (Y : Matrix (Fin m) (Fin m) ℂ)
    (hX : inverseQRChecked b Y=some (inverseQR b Y))
    (hQ : guardedMatrix R (qrHouseholderQ b Y)=some (qrHouseholderQ b Y))
    (hT : guardedMatrix R (qrHouseholderR b Y)=some (qrHouseholderR b Y))
    (hI : guardedMatrix R (inverseQR b Y)=some (inverseQR b Y)) :
    guardedInverseQR b R Y=some (inverseQR b Y) := by
  simp [guardedInverseQR,hX,hQ,hT,hI]

theorem checkedNewtonStep_eq (b : ℕ) {m : ℕ} (R : ℝ)
    (Y : Matrix (Fin m) (Fin m) ℂ)
    (hI : guardedInverseQR b R Y=some (inverseQR b Y))
    (hY : guardedMatrix R (roundedNewtonStep b Y)=some (roundedNewtonStep b Y)) :
    checkedNewtonStep b R Y=some (roundedNewtonStep b Y) := by
  simpa [checkedNewtonStep,hI,roundedNewtonStep] using hY

theorem checkedNewtonOrbit_eq (b : ℕ) {m : ℕ} (R : ℝ)
    (Y0 : Matrix (Fin m) (Fin m) ℂ) (N : ℕ)
    (h0 : guardedMatrix R Y0=some Y0)
    (hstep : ∀ j, j < N → checkedNewtonStep b R ((roundedNewtonStep b)^[j] Y0)=
      some ((roundedNewtonStep b)^[j+1] Y0)) :
    checkedNewtonOrbit b R Y0 N=some ((roundedNewtonStep b)^[N] Y0) := by
  induction N with
  | zero => simpa only [checkedNewtonOrbit,Function.iterate_zero, id_eq] using h0
  | succ N ih =>
    have hi := ih (fun j hj => hstep j (by omega))
    simp only [checkedNewtonOrbit,hi,Option.bind_some]
    exact hstep N (by omega)

theorem guarded_inverse_of_bounds (b : ℕ) (hb : 2 ≤ b) {m : ℕ} (hm : 1 ≤ m)
    (Y : Matrix (Fin m) (Fin m) ℂ) (hY : IsUnit Y) (R K B V q : ℝ)
    (hR : 2 ≤ R) (hK : 1 ≤ K) (hB : 1 ≤ B) (hV0 : 0 ≤ V)
    (hKR : K≤R) (hBR : B≤R) (hVR : V≤R)
    (hkernel : (2 : ℝ)^20*(m : ℝ)^6*roundingUnit b≤q)
    (hinverse : q*(K*B)^2≤1/16)
    (hYn : spectralNorm Y≤2*(K*B)) (hYi : spectralNorm Y⁻¹≤2*(K*B)) :
    guardedInverseQR b R Y=some (inverseQR b Y) := by
  have hu := (roundingUnit_pos b).le
  have hK0 : 0 ≤ K := by linarith
  have hB0 : 0 ≤ B := by linarith
  have hq0 : 0 ≤ q := (by positivity : 0 ≤ (2 : ℝ)^20*(m : ℝ)^6*roundingUnit b).trans hkernel
  have hkappa : spectralNorm Y*spectralNorm Y⁻¹≤4*(K*B)^2 := by
    have ht := mul_le_mul hYn hYi (spectralNorm_nonneg _) (by positivity : 0 ≤ 2*(K*B))
    nlinarith
  have hksmall : (2 : ℝ)^20*(m : ℝ)^6*roundingUnit b*
      (spectralNorm Y*spectralNorm Y⁻¹)≤1/4 := by
    have ht := mul_le_mul hkernel hkappa
      (mul_nonneg (spectralNorm_nonneg _) (spectralNorm_nonneg _)) hq0
    nlinarith
  obtain ⟨hU,hT⟩ := inverseQR_data_bounds b hb hm Y hY hksmall
  have hI := (inverseQR_error_and_norm b hb hm Y hY hksmall).1
  have hQ : spectralNorm (qrHouseholderQ b Y)≤2 := by
    simpa only [qrHouseholderQ,spectralNorm_conjTranspose] using hU
  have henv0 : 0 ≤ 4*K*V := by positivity
  have hKB0 : 0 ≤ 4*K*B := by positivity
  apply guardedInverseQR_eq b R Y (inverseQRChecked_eq b hb hm Y hY hksmall)
  · apply guardedMatrix_of_envelope R K B V _ hR hK0 hB0 hV0 hKR hBR hVR
    linarith
  · apply guardedMatrix_of_envelope R K B V _ hR hK0 hB0 hV0 hKR hBR hVR
    nlinarith
  · apply guardedMatrix_of_envelope R K B V _ hR hK0 hB0 hV0 hKR hBR hVR
    nlinarith


theorem actual_checked_orbit_eq (b : ℕ) (hb : 2 ≤ b) {m : ℕ} (hm : 0 < m)
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ) (R0 a K q : ℝ)
    (hR0 : 1 ≤ R0) (ha : 0 < a) (ha1 : a ≤ 1) (hK : 1 ≤ K)
    (hlamNorm : ∀ i, ‖lam i‖ ≤ R0) (hlamRe : ∀ i, a ≤ |(lam i).re|)
    (hV : spectralNorm (V : Matrix (Fin m) (Fin m) ℂ) *
      spectralNorm ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ K)
    (hkernel : (2 : ℝ)^20*(m : ℝ)^6*roundingUnit b≤q)
    (hinverse : q≤1/(16*(K*scalarOrbitBound R0 a)^2))
    (N : ℕ) (hstable : q≤1/((2 : ℝ)^31*((N : ℝ)+1)*K^8*(scalarOrbitBound R0 a)^16))
    (Y0 : Matrix (Fin m) (Fin m) ℂ)
    (h0 : spectralNorm (Y0-similarDiagonal V lam)≤q*(K*scalarOrbitBound R0 a)^3)
    (R VG : ℝ) (hR : 2≤R) (hKR : K≤R) (hBR : scalarOrbitBound R0 a≤R)
    (hVG0 : 0≤VG) (hVGR : VG≤R) :
    checkedNewtonOrbit b R Y0 N=some ((roundedNewtonStep b)^[N] Y0) := by
  let B := scalarOrbitBound R0 a
  have hB4 : 4≤B := scalarOrbitBound_ge_four R0 a hR0 ha ha1
  have hK0 : 0≤K := by linarith
  have hB0 : 0≤B := by linarith
  have hprefix := actual_sign_prefixes b hb hm V lam R0 a K q hR0 ha ha1 hK
    hlamNorm hlamRe hV hkernel hinverse N hstable Y0 h0
  have hguard (j : ℕ) (hj : j≤N) :
      guardedMatrix R ((roundedNewtonStep b)^[j] Y0)=some ((roundedNewtonStep b)^[j] Y0) := by
    have hn := (hprefix j hj).2.1
    apply guardedMatrix_of_envelope R K B VG _ hR hK0 hB0 hVG0 hKR hBR hVGR
    have ht : 0≤4*K*VG := by positivity
    nlinarith
  apply checkedNewtonOrbit_eq b R Y0 N (by simpa only [Function.iterate_zero,id_eq] using hguard 0 (by omega))
  intro j hj
  have hp := hprefix j (by omega)
  have hBpos : 0<B := by linarith
  have hi : q*(K*B)^2≤1/16 := by
    have ht := (le_div_iff₀ (by positivity : 0<16*(K*B)^2)).mp hinverse
    nlinarith
  have hI := guarded_inverse_of_bounds b hb (by omega) ((roundedNewtonStep b)^[j] Y0) hp.1
    R K B VG q hR hK (by linarith) hVG0 hKR hBR hVGR hkernel hi hp.2.1 hp.2.2.1
  have hnext := hguard (j+1) (by omega)
  have hstep := checkedNewtonStep_eq b R ((roundedNewtonStep b)^[j] Y0) hI
    (by simpa only [Function.iterate_succ_apply'] using hnext)
  simpa only [Function.iterate_succ_apply'] using hstep

theorem actual_checked_sign_prescribed_count (b : ℕ) (hb : 2 ≤ b) {m : ℕ} (hm : 0<m)
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ) (R0 a K tau q : ℝ)
    (hR0 : 1≤R0) (ha : 0<a) (ha1 : a≤1) (hK : 1≤K) (htau : 0<tau) (htau1 : tau<1)
    (hlamNorm : ∀ i, ‖lam i‖≤R0) (hlamRe : ∀ i, a≤|(lam i).re|)
    (hV : spectralNorm (V : Matrix (Fin m) (Fin m) ℂ) *
      spectralNorm ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹)≤K)
    (hkernel : (2 : ℝ)^20*(m : ℝ)^6*roundingUnit b≤q)
    (hinverse : q≤1/(16*(K*scalarOrbitBound R0 a)^2))
    (hstable : q≤1/((2 : ℝ)^31*
      ((scalarSignCountN (scalarOrbitBound R0 a) (scalarSignCountJ K tau) : ℝ)+1)*
      K^8*(scalarOrbitBound R0 a)^16))
    (haccurate : q≤tau/((2 : ℝ)^16*
      ((scalarSignCountN (scalarOrbitBound R0 a) (scalarSignCountJ K tau) : ℝ)+1)*
      K^5*(scalarOrbitBound R0 a)^9))
    (Y0 : Matrix (Fin m) (Fin m) ℂ)
    (h0 : spectralNorm (Y0-similarDiagonal V lam)≤q*(K*scalarOrbitBound R0 a)^3)
    (R VG : ℝ) (hR : 2≤R) (hKR : K≤R) (hBR : scalarOrbitBound R0 a≤R)
    (hVG0 : 0≤VG) (hVGR : VG≤R) :
    ∃ Y : Matrix (Fin m) (Fin m) ℂ,
      checkedNewtonOrbit b R Y0 (scalarSignCountN (scalarOrbitBound R0 a) (scalarSignCountJ K tau))=some Y ∧
      IsUnit Y ∧ spectralNorm (Y-referenceSign V lam)<tau/2 := by
  have hc := actual_checked_orbit_eq b hb hm V lam R0 a K q hR0 ha ha1 hK
    hlamNorm hlamRe hV hkernel hinverse _ hstable Y0 h0 R VG hR hKR hBR hVG0 hVGR
  have he := actual_sign_prescribed_count b hb hm V lam R0 a K tau q hR0 ha ha1 hK htau htau1
    hlamNorm hlamRe hV hkernel hinverse hstable haccurate Y0 h0
  exact ⟨_,hc,he⟩

end SchurFormal.ActualSignIteration
