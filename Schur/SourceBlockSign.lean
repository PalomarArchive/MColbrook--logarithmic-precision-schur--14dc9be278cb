module
public import Schur.ShiftedSign
public import Schur.ComputedTraceRankSource
public section
namespace SchurFormal.ShiftedSign
set_option backward.isDefEq.respectTransparency false
open MatrixNewton ActualSignIteration

theorem source_block_sign (b : ℕ) (hb : 2≤b) {m : ℕ} (hm : 0<m)
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m→ℂ)
    (C : Matrix (Fin m) (Fin m) ℂ) (hCeq : C=similarDiagonal V lam)
    (horizontal : Bool) (cut K eta tau q R VG : ℝ)
    (hC : spectralNorm C≤3) (hc : |cut|≤5) (hK : 1≤K) (heta : 0<eta) (heta2 : eta≤2)
    (htau : 0<tau) (htau1 : tau<1)
    (hV : spectralNorm (V : Matrix (Fin m) (Fin m) ℂ) *
      spectralNorm ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹)≤K)
    (hseparation : ∀ i, eta/2≤|(shiftedEigenvalues horizontal lam cut i).re|)
    (hkernel : (2 : ℝ)^20*(m : ℝ)^6*roundingUnit b≤q) (hqsmall : q≤1/4)
    (hinverse : q≤1/(16*(K*(162/eta))^2))
    (hstable : q≤1/((2 : ℝ)^31*
      ((scalarSignCountN (162/eta) (scalarSignCountJ K tau) : ℝ)+1)*K^8*(162/eta)^16))
    (haccurate : q≤tau/((2 : ℝ)^16*
      ((scalarSignCountN (162/eta) (scalarSignCountJ K tau) : ℝ)+1)*K^5*(162/eta)^9))
    (hR : 2≤R) (hKR : K≤R) (hBR : 162/eta≤R) (hVG0 : 0≤VG) (hVGR : VG≤R) :
    ∃ Y : Matrix (Fin m) (Fin m) ℂ,
      checkedNewtonOrbit b R (roundedInitialShift b horizontal C cut)
        (scalarSignCountN (162/eta) (scalarSignCountJ K tau))=some Y ∧
      IsUnit Y ∧
      spectralNorm (Y-referenceSign V (shiftedEigenvalues horizontal lam cut))<tau/2 := by
  have ha : 0<eta/2 := by positivity
  have ha1 : eta/2≤1 := by linarith
  have hB := shifted_scalarOrbitBound eta heta
  have hB4 : 4≤162/eta := by
    rw [← hB]
    exact scalarOrbitBound_ge_four 8 (eta/2) (by norm_num) ha ha1
  have hu := (roundingUnit_pos b).le
  have hD : (m : ℝ)^2*roundingUnit b≤q :=
    (mul_le_mul_of_nonneg_right (dimension_square_le_kernel_power m (by omega)) hu).trans hkernel
  have h0raw := roundedInitialShift_local_error b hb (by omega) horizontal C cut q K (162/eta)
    hC hc hqsmall hD hK hB4
  have h0 : spectralNorm
      (roundedInitialShift b horizontal C cut-similarDiagonal V (shiftedEigenvalues horizontal lam cut))≤
      q*(K*scalarOrbitBound 8 (eta/2))^3 := by
    rw [← shiftReference_diagonalization,← hCeq]
    simpa only [hB] using h0raw
  have hnorm (i : Fin m) : ‖shiftedEigenvalues horizontal lam cut i‖≤8 :=
    shiftedEigenvalues_norm hm horizontal V lam cut (by rw [← hCeq]; exact hC) hc i
  have h := actual_checked_sign_prescribed_count b hb hm V (shiftedEigenvalues horizontal lam cut)
    8 (eta/2) K tau q (by norm_num) ha ha1 hK htau htau1 hnorm hseparation hV hkernel
    (by simpa only [hB] using hinverse) (by simpa only [hB] using hstable)
    (by simpa only [hB] using haccurate) (roundedInitialShift b horizontal C cut) h0
    R VG hR hKR (by simpa only [hB] using hBR) hVG0 hVGR
  simpa only [hB] using h


theorem guarded_projector_and_rank (b : ℕ) (hb : 2≤b) {n m : ℕ}
    (hn : 1≤n) (hm : 1≤m) (hmn : m≤n)
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m→ℂ)
    (Y : Matrix (Fin m) (Fin m) ℂ) (K B VG tau q R : ℝ)
    (hK : 1≤K) (hB : 1≤B) (hVG0 : 0≤VG) (htau : 0<tau) (htau1 : tau<1)
    (hV : spectralNorm (V : Matrix (Fin m) (Fin m) ℂ) *
      spectralNorm ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹)≤K)
    (hkernel : (2 : ℝ)^20*(m : ℝ)^6*roundingUnit b≤q)
    (hprojector : q≤tau/(4*(K+1))) (hrank : q≤1/(64*(n : ℝ)*K))
    (htauBudget : tau≤1/(16*(n : ℝ)))
    (hsign : spectralNorm (Y-referenceSign V lam)<tau/2)
    (hR : 2≤R) (hKR : K≤R) (hBR : B≤R) (hVGR : VG≤R) :
    guardedMatrix R (ComputedProjector.roundedProjector b Y)=
      some (ComputedProjector.roundedProjector b Y) ∧
    TraceRank.traceRank b m (RoundedSum.roundedTrace b (ComputedProjector.roundedProjector b Y))=
      some (ComputedProjector.projectorRangeRank V lam) ∧
    spectralNorm (ComputedProjector.roundedProjector b Y-ComputedProjector.negativeProjector V lam)<tau/2 ∧
    spectralNorm (ComputedProjector.roundedProjector b Y)≤2*K := by
  have hproj := ComputedProjector.roundedProjector_error b hb hm V lam Y K q tau
    hK htau htau1 hV hkernel hprojector hsign
  have hP := ComputedProjector.negativeProjector_norm_le V lam K hV
  have hPt : spectralNorm (ComputedProjector.roundedProjector b Y)≤2*K := by
    have ht := spectralNorm_add_le
      (ComputedProjector.roundedProjector b Y-ComputedProjector.negativeProjector V lam)
      (ComputedProjector.negativeProjector V lam)
    rw [sub_add_cancel] at ht
    linarith
  have hK0 : 0≤K := by linarith
  have hB0 : 0≤B := by linarith
  have hKB : K≤K*B := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hB hK0
  have hguard : guardedMatrix R (ComputedProjector.roundedProjector b Y)=
      some (ComputedProjector.roundedProjector b Y) := by
    apply guardedMatrix_of_envelope R K B VG _ hR hK0 hB0 hVG0 hKR hBR hVGR
    have ht : 0≤4*K*VG := by positivity
    nlinarith
  exact ⟨hguard,ComputedProjector.computed_trace_rank_correct_source b hb hn hm hmn
    V lam Y K q tau hK htau htau1 hV hkernel hprojector hrank htauBudget hsign,hproj,hPt⟩

end SchurFormal.ShiftedSign
