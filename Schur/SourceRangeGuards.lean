module
public import Schur.LocalSplitValue
public import Schur.QRChecked
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

theorem qrPadToSquare_norm {m r : ℕ} (hr : r≤m) (O : Matrix (Fin m) (Fin r) ℂ) :
    spectralNorm (qrPadToSquare hr O)=qrRectangularNorm O := by
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [qrPadToSquare_eq_padRight,qrPadRight_norm]

theorem full_qr_output_norms (b : ℕ) (hb : 2≤b) {m : ℕ} (hm : 1≤m)
    (A : Matrix (Fin m) (Fin m) ℂ) (q : ℝ)
    (hkernel : (2 : ℝ)^20*(m : ℝ)^6*roundingUnit b≤q) (hq : q≤1/4) :
    spectralNorm (qrHouseholderQ b A)≤1+q ∧
      spectralNorm (qrHouseholderR b A)≤(1+q)*spectralNorm A := by
  obtain ⟨Z,D,hZ,hfactor,hQ,hD,htri⟩ := qrHouseholder_kernel_C0 b hb hm A (hkernel.trans hq)
  have hZn := BasisAccumulation.unitary_spectralNorm_eq_one (by omega) Z hZ
  have hQn := spectralNorm_add_le (qrHouseholderQ b A-Z) Z
  rw [sub_add_cancel,hZn] at hQn
  have hQerr := hQ.trans hkernel
  have hDn : spectralNorm D≤q*spectralNorm A :=
    hD.trans (mul_le_mul_of_nonneg_right hkernel (spectralNorm_nonneg A))
  have hZleft : Z.conjTranspose*Z=1 := hZ.1
  have hR : qrHouseholderR b A=Z.conjTranspose*(A+D) := by
    rw [hfactor,← mul_assoc,hZleft,one_mul]
  have hRnorm := spectralNorm_mul_le Z.conjTranspose (A+D)
  rw [spectralNorm_conjTranspose,hZn,one_mul] at hRnorm
  have hAD := spectralNorm_add_le A D
  refine ⟨by linarith,?_⟩
  rw [hR]
  nlinarith

theorem guarded_qr_of_formed_bound (b : ℕ) (hb : 2≤b) {m : ℕ} (hm : 1≤m)
    (A : Matrix (Fin m) (Fin m) ℂ) (q K B V R : ℝ)
    (hkernel : (2 : ℝ)^20*(m : ℝ)^6*roundingUnit b≤q) (hq : q≤1/4)
    (hK : 1≤K) (hB : 1≤B) (hV : 1≤V) (hR : 2≤R)
    (hKR : K≤R) (hBR : B≤R) (hVR : V≤R)
    (hA : spectralNorm A≤2*K*V) :
    guardedMatrix R A=some A ∧
      qrHouseholderChecked b A=some (qrHouseholderQ b A,qrHouseholderR b A) ∧
      guardedMatrix R (qrHouseholderQ b A)=some (qrHouseholderQ b A) ∧
      guardedMatrix R (qrHouseholderR b A)=some (qrHouseholderR b A) := by
  have hK0 : 0≤K := by linarith
  have hB0 : 0≤B := by linarith
  have hV0 : 0≤V := by linarith
  have hKB0 : 0≤4*K*B := by positivity
  have hKV0 : 0≤K*V := by positivity
  obtain ⟨hQn,hRn⟩ := full_qr_output_norms b hb hm A q hkernel hq
  have hsmall := (qrKernel_roundingUnit_small b m hm (hkernel.trans hq)).trans
    (by norm_num : (1/1024 : ℝ)≤1/128)
  have hQR := qrHouseholderChecked_eq b hb hsmall A
  have hRcap : spectralNorm (qrHouseholderR b A)≤4*K*V := by
    have hu := (roundingUnit_pos b).le
    have hq0 : 0≤q := (by positivity : 0≤(2 : ℝ)^20*(m : ℝ)^6*roundingUnit b).trans hkernel
    have ht := mul_le_mul_of_nonneg_left hA (by linarith : 0≤1+q)
    have ht' := mul_le_mul_of_nonneg_right hq (show 0≤2*K*V by positivity)
    nlinarith
  refine ⟨?_,hQR,?_,?_⟩
  · apply guardedMatrix_of_envelope R K B V _ hR hK0 hB0 hV0 hKR hBR hVR
    nlinarith
  · apply guardedMatrix_of_envelope R K B V _ hR hK0 hB0 hV0 hKR hBR hVR
    nlinarith
  · apply guardedMatrix_of_envelope R K B V _ hR hK0 hB0 hV0 hKR hBR hVR
    linarith

theorem finite_range_sample_norm {m r : ℕ} (O Oh : Matrix (Fin m) (Fin r) ℂ)
    (n : ℕ) (hn : 1≤n) (K V zeta eps : ℝ) (hK : 1≤K) (hV : 1≤V)
    (hzeta : 0≤zeta) (heps : eps≤1)
    (hO : qrRectangularNorm O≤V) (hOh : qrRectangularNorm (Oh-O)≤(n : ℝ)*zeta)
    (hbudget : zeta≤eps/(16*K*(n : ℝ))) : qrRectangularNorm Oh≤2*V := by
  have hnR : (1 : ℝ)≤n := by exact_mod_cast hn
  have hz0 : 0≤(n : ℝ)*zeta := mul_nonneg (Nat.cast_nonneg _) hzeta
  have hz := (le_div_iff₀ (by positivity : 0<16*K*(n : ℝ))).mp hbudget
  have hkz := mul_nonneg hz0 (sub_nonneg.mpr hK)
  have hz1 : (n : ℝ)*zeta≤1 := by nlinarith
  have ht := RectangularRange.rectangularNorm_add_le (Oh-O) O
  rw [sub_add_cancel] at ht
  linarith


theorem source_range_guards (b : ℕ) (hb : 2≤b) {m r : ℕ} (hm : 1≤m) (hr : r≤m)
    (n : ℕ) (hn : 1≤n) (P Pt : Matrix (Fin m) (Fin m) ℂ)
    (O Oh : Matrix (Fin m) (Fin r) ℂ) (K B V q tau zeta eps R : ℝ)
    (hK : 1≤K) (hB : 1≤B) (hV : 1≤V)
    (hq0 : 0≤q) (htau0 : 0≤tau) (hzeta0 : 0≤zeta) (heps0 : 0≤eps) (heps1 : eps≤1)
    (hkernel : (2 : ℝ)^20*(m : ℝ)^6*roundingUnit b≤q) (hqsmall : q≤1/4)
    (hP : spectralNorm P≤K) (hPt : spectralNorm (Pt-P)≤tau)
    (hO : qrRectangularNorm O≤V) (hOh : qrRectangularNorm (Oh-O)≤(n : ℝ)*zeta)
    (htau : tau≤eps/(4*V)) (hzeta : zeta≤eps/(16*K*(n : ℝ)))
    (hq : q≤eps/(32*K*V))
    (hR : 2≤R) (hKR : K≤R) (hBR : B≤R) (hVR : V≤R) :
    let A := qrPadToSquare hr (roundedRangeProduct b hr Pt Oh)
    guardedMatrix R (qrPadToSquare hr Oh)=some (qrPadToSquare hr Oh) ∧
      guardedMatrix R A=some A ∧
      qrHouseholderChecked b A=some (qrHouseholderQ b A,qrHouseholderR b A) ∧
      guardedMatrix R (qrHouseholderQ b A)=some (qrHouseholderQ b A) ∧
      guardedMatrix R (qrHouseholderR b A)=some (qrHouseholderR b A) := by
  dsimp only
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le hr
  have hbud := RectangularRange.range_formation_budgets b hb r s n hm P Pt O Oh
    K V q tau zeta eps hK hV hq0 htau0 hzeta0 heps0 heps1 hn hkernel hqsmall
    hP hPt hO hOh htau hzeta hq
  have hA : spectralNorm (qrPadToSquare hr (roundedRangeProduct b hr Pt Oh))≤2*K*V := by
    rw [qrPadToSquare_norm,roundedRangeProduct_append]
    exact hbud.2.1
  have hOhN : spectralNorm (qrPadToSquare hr Oh)≤2*V := by
    rw [qrPadToSquare_norm]
    exact finite_range_sample_norm O Oh n hn K V zeta eps hK hV hzeta0 heps1 hO hOh hzeta
  have hK0 : 0≤K := by linarith
  have hB0 : 0≤B := by linarith
  have hV0 : 0≤V := by linarith
  have hKV : V≤K*V := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hK hV0
  have hOhG : guardedMatrix R (qrPadToSquare hr Oh)=some (qrPadToSquare hr Oh) := by
    apply guardedMatrix_of_envelope R K B V _ hR hK0 hB0 hV0 hKR hBR hVR
    have ht : 0≤4*K*B := by positivity
    nlinarith
  exact ⟨hOhG,guarded_qr_of_formed_bound b hb hm _ q K B V R hkernel hqsmall
    hK hB hV hR hKR hBR hVR hA⟩
end SchurFormal.SubdivisionValue
