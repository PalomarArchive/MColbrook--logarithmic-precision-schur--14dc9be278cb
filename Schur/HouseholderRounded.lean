module

public import Schur.HouseholderExact
public import Schur.HouseholderNorm
public import Schur.MatrixEntryBounds
public import Mathlib.Tactic

/-! Concrete rounded Householder phase, leading-entry construction and
vector normalisation. The finite primitive recurrences are inherited from
HouseholderNorm and ComplexRounding. This module proves the local vector
constants, not the complete QR or inverse backward-error theorem. -/

public section

namespace SchurFormal

open WithLp
open scoped ComplexConjugate

@[expose] noncomputable def qrRoundedPhase (b : ℕ) (z : ℂ) : ℂ :=
  if qrRoundedNorm b [z] = 0 then 1
  else roundComplex b (z / (qrRoundedNorm b [z] : ℂ))

theorem qrRoundedNorm_singleton_error (b : ℕ) (hb : 2 ≤ b) (z : ℂ)
    (hsmall : roundingUnit b ≤ 1 / 4) :
    |qrRoundedNorm b [z] - ‖z‖| ≤ 16 * roundingUnit b * ‖z‖ := by
  simpa [qrExactNormSq, Real.sqrt_sq_eq_abs] using
    qrRoundedNorm_error b hb [z] (by simpa using hsmall)

theorem qrRoundedNorm_singleton_zero_iff (b : ℕ) (hb : 2 ≤ b) (z : ℂ) :
    qrRoundedNorm b [z] = 0 ↔ z = 0 := by
  simpa using qrRoundedNorm_eq_zero_iff b hb [z]

theorem phase_real_scale_error (z : ℂ) (r : ℝ) :
    ‖z - householderPhase z * (r : ℂ)‖ = |‖z‖ - r| := by
  have hid : z - householderPhase z * (r : ℂ) =
      householderPhase z * ((‖z‖ - r : ℝ) : ℂ) := by
    push_cast
    rw [mul_sub, householderPhase_mul_norm]
  rw [hid, norm_mul, householderPhase_norm, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- This is the phase computed by two real divisions after the rounded
singleton norm, including the prescribed zero-leading-entry branch. -/
theorem qrRoundedPhase_error (b : ℕ) (hb : 2 ≤ b) (z : ℂ)
    (hsmall : roundingUnit b ≤ 1 / 64) :
    ‖qrRoundedPhase b z - householderPhase z‖ ≤ 32 * roundingUnit b := by
  by_cases hz : z = 0
  · simp [qrRoundedPhase, hz, qrRoundedNorm_singleton_zero_iff b hb,
      householderPhase_zero, (roundingUnit_pos b).le]
  · let r := qrRoundedNorm b [z]
    let u := roundingUnit b
    have hu : 0 ≤ u := (roundingUnit_pos b).le
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hrne : r ≠ 0 := by
      exact (qrRoundedNorm_singleton_zero_iff b hb z).not.mpr hz
    have hrpos : 0 < r := lt_of_le_of_ne (qrRoundedNorm_nonneg b hb [z]) (Ne.symm hrne)
    have hrcomplex : (r : ℂ) ≠ 0 := by exact_mod_cast hrne
    have hn : |r - ‖z‖| ≤ 16 * u * ‖z‖ :=
      qrRoundedNorm_singleton_error b hb z (hsmall.trans (by norm_num))
    have hrlower : 3 / 4 * ‖z‖ ≤ r := by
      have hlo := (abs_le.mp hn).1
      have hproduct := mul_le_mul_of_nonneg_right hsmall hpos.le
      change u * ‖z‖ ≤ _ at hproduct
      nlinarith
    have hqnorm : ‖z / (r : ℂ)‖ * r = ‖z‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos]
      exact div_mul_cancel₀ _ hrne
    have hround := mul_le_mul_of_nonneg_right
      (roundComplex_error b hb (z / (r : ℂ))) hrpos.le
    have hround' : ‖roundComplex b (z / (r : ℂ)) - z / (r : ℂ)‖ * r ≤ u * ‖z‖ := by
      simpa only [mul_assoc, hqnorm] using hround
    have hexact : ‖z / (r : ℂ) - householderPhase z‖ * r = |r - ‖z‖| := by
      have hid : (z / (r : ℂ) - householderPhase z) * (r : ℂ) =
          z - householderPhase z * (r : ℂ) := by field_simp
      calc
        _ = ‖(z / (r : ℂ) - householderPhase z) * (r : ℂ)‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos]
        _ = _ := by rw [hid, phase_real_scale_error, abs_sub_comm]
    have htri := norm_add_le (roundComplex b (z / (r : ℂ)) - z / (r : ℂ))
      (z / (r : ℂ) - householderPhase z)
    rw [sub_add_sub_cancel] at htri
    have hw := mul_le_mul_of_nonneg_right htri hrpos.le
    have he : ‖roundComplex b (z / (r : ℂ)) - householderPhase z‖ * r ≤
        17 * u * ‖z‖ := by nlinarith [hw, hround', hexact, hn]
    have htarget := mul_le_mul_of_nonneg_left hrlower (by positivity : 0 ≤ 32 * u)
    have hcoeff : 17 * u * ‖z‖ ≤ 32 * u * r := by nlinarith
    have hcancel : ‖roundComplex b (z / (r : ℂ)) - householderPhase z‖ ≤ 32 * u := by
      nlinarith [he, hcoeff]
    change ‖(if r = 0 then 1 else roundComplex b (z / (r : ℂ))) - householderPhase z‖ ≤ 32 * u
    rw [ite_eq_right hrne]
    exact hcancel

@[expose] noncomputable def qrRoundVector (b : ℕ) {n : ℕ}
    (x : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  toLp 2 (fun i => roundComplex b (x i))

theorem qrRoundVector_error (b : ℕ) (hb : 2 ≤ b) {n : ℕ}
    (x : EuclideanSpace ℂ (Fin n)) :
    ‖qrRoundVector b x - x‖ ≤ roundingUnit b * ‖x‖ := by
  have hu := (roundingUnit_pos b).le
  have he (i : Fin n) := roundComplex_error b hb (x i)
  have hs : ‖qrRoundVector b x - x‖ ^ 2 ≤ (roundingUnit b * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq,
      Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    change ‖roundComplex b (x i) - x i‖ ^ 2 ≤ roundingUnit b ^ 2 * ‖x i‖ ^ 2
    simpa only [mul_pow] using
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hu (norm_nonneg _))).mpr (he i)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hu (norm_nonneg _))).mp hs

@[expose] noncomputable def qrRoundedLeadingUpdate (b : ℕ) (z : ℂ) (r : ℝ) : ℂ :=
  roundComplex b (z + roundComplex b (qrRoundedPhase b z * (r : ℂ)))

theorem qrRoundedLeadingUpdate_error (b : ℕ) (hb : 2 ≤ b) (z : ℂ)
    (m σ r : ℝ) (hm : 1 ≤ m) (hσ : ‖z‖ ≤ σ) (hr : 0 ≤ r)
    (hsmall : m * roundingUnit b ≤ 1 / 128)
    (hrerr : |r - σ| ≤ 16 * m * roundingUnit b * σ) :
    ‖qrRoundedLeadingUpdate b z r - (z + householderPhase z * (σ : ℂ))‖ ≤
      64 * m * roundingUnit b * σ := by
  let u := roundingUnit b
  let p := qrRoundedPhase b z
  let φ := householderPhase z
  let q := roundComplex b (p * (r : ℂ))
  have hu : 0 ≤ u := (roundingUnit_pos b).le
  have hσ0 : 0 ≤ σ := (norm_nonneg z).trans hσ
  have hmu : u ≤ m * u := by nlinarith
  have husmall : u ≤ 1 / 128 := hmu.trans hsmall
  have hp : ‖p - φ‖ ≤ 32 * u :=
    qrRoundedPhase_error b hb z (husmall.trans (by norm_num))
  have hpNorm : ‖p‖ ≤ 5 / 4 := by
    have ht := norm_add_le (p - φ) φ
    rw [sub_add_cancel, householderPhase_norm] at ht
    nlinarith
  have hrNorm : r ≤ 9 / 8 * σ := by
    have h := (abs_le.mp hrerr).2
    have hbound := mul_le_mul_of_nonneg_right hsmall hσ0
    change m * u * σ ≤ _ at hbound
    nlinarith
  have hpr : ‖p * (r : ℂ)‖ ≤ 45 / 32 * σ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
    have h := mul_le_mul hpNorm hrNorm hr (by norm_num : (0 : ℝ) ≤ 5 / 4)
    nlinarith
  have hqErr : ‖q - p * (r : ℂ)‖ ≤ 2 * u * σ := by
    exact (roundComplex_error b hb _).trans
      ((mul_le_mul_of_nonneg_left hpr hu).trans (by nlinarith [mul_nonneg hu hσ0]))
  have hqNorm : ‖q‖ ≤ 2 * σ := by
    have ht := norm_add_le (q - p * (r : ℂ)) (p * (r : ℂ))
    rw [sub_add_cancel] at ht
    have hbound := mul_le_mul_of_nonneg_right husmall hσ0
    nlinarith
  have hPhaseRad : ‖p * (r : ℂ) - φ * (σ : ℂ)‖ ≤
      36 * u * σ + 16 * m * u * σ := by
    have hid : p * (r : ℂ) - φ * (σ : ℂ) =
        (p - φ) * (r : ℂ) + φ * ((r - σ : ℝ) : ℂ) := by push_cast; ring
    rw [hid]
    have ht := norm_add_le ((p - φ) * (r : ℂ)) (φ * ((r - σ : ℝ) : ℂ))
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr, φ, householderPhase_norm, one_mul] at ht
    have hproduct := mul_le_mul hp hrNorm hr (by positivity : 0 ≤ 32 * u)
    nlinarith
  have haddErr : ‖roundComplex b (z + q) - (z + q)‖ ≤ 3 * u * σ := by
    have ht := norm_add_le z q
    have hn : ‖z + q‖ ≤ 3 * σ := by linarith
    have h := (roundComplex_error b hb _).trans (mul_le_mul_of_nonneg_left hn hu)
    nlinarith
  have hid : roundComplex b (z + q) - (z + φ * (σ : ℂ)) =
      (roundComplex b (z + q) - (z + q)) +
        (q - p * (r : ℂ)) + (p * (r : ℂ) - φ * (σ : ℂ)) := by ring
  have ht1 := norm_add_le (roundComplex b (z + q) - (z + q)) (q - p * (r : ℂ))
  have ht2 := norm_add_le ((roundComplex b (z + q) - (z + q)) + (q - p * (r : ℂ)))
    (p * (r : ℂ) - φ * (σ : ℂ))
  rw [← hid] at ht2
  have hweighted := mul_le_mul_of_nonneg_right hmu hσ0
  change ‖roundComplex b (z + q) - (z + φ * (σ : ℂ))‖ ≤ 64 * m * u * σ
  nlinarith [ht1, ht2, haddErr, hqErr, hPhaseRad, hweighted]

@[expose] noncomputable def qrRoundedHouseholderVector (b : ℕ) {n : ℕ}
    (k : Fin n) (x : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  toLp 2 (Function.update (ofLp x) k
    (qrRoundedLeadingUpdate b (x k) (qrRoundedNorm b (List.ofFn (ofLp x)))))

theorem qrRoundedHouseholderVector_difference {n : ℕ} (b : ℕ) (k : Fin n)
    (x : EuclideanSpace ℂ (Fin n)) :
    qrRoundedHouseholderVector b k x -
      householderVector (PiLp.single 2 k (1 : ℂ)) x =
      PiLp.single 2 k (qrRoundedLeadingUpdate b (x k)
        (qrRoundedNorm b (List.ofFn (ofLp x))) -
          (x k + householderPhase (x k) * (‖x‖ : ℂ))) := by
  ext i
  by_cases hik : i = k
  · subst i
    simp [qrRoundedHouseholderVector, householderVector, EuclideanSpace.inner_single_left]
  · simp [qrRoundedHouseholderVector, householderVector,
      EuclideanSpace.inner_single_left, hik]

theorem qrRoundedHouseholderVector_error (b : ℕ) (hb : 2 ≤ b) {n : ℕ}
    (k : Fin n) (x : EuclideanSpace ℂ (Fin n))
    (hsmall : (n : ℝ) * roundingUnit b ≤ 1 / 128) :
    ‖qrRoundedHouseholderVector b k x -
      householderVector (PiLp.single 2 k (1 : ℂ)) x‖ ≤
      64 * (n : ℝ) * roundingUnit b * ‖x‖ := by
  have hn : (1 : ℝ) ≤ n := by
    exact_mod_cast (show 1 ≤ n by have h := k.isLt; omega)
  have he := qrRoundedNorm_ofFn_error b hb (ofLp x)
    (hsmall.trans (by norm_num))
  rw [euclideanNorm_ofLp] at he
  have hlead := qrRoundedLeadingUpdate_error b hb (x k) (n : ℝ) ‖x‖
    (qrRoundedNorm b (List.ofFn (ofLp x))) hn (PiLp.norm_apply_le x k)
    (qrRoundedNorm_nonneg b hb _) hsmall he
  rw [qrRoundedHouseholderVector_difference]
  simpa using hlead

theorem qrRoundedHouseholderVector_ne_zero (b : ℕ) (hb : 2 ≤ b) {n : ℕ}
    (k : Fin n) (x : EuclideanSpace ℂ (Fin n)) (hx : x ≠ 0)
    (hsmall : (n : ℝ) * roundingUnit b ≤ 1 / 128) :
    qrRoundedHouseholderVector b k x ≠ 0 := by
  have he := qrRoundedHouseholderVector_error b hb k x hsmall
  have hl := householderVector_norm_lower (PiLp.single 2 k (1 : ℂ)) x (by simp)
  have hs := mul_le_mul_of_nonneg_right hsmall (norm_nonneg x)
  have hp := norm_pos_iff.mpr hx
  intro hzero
  rw [hzero, zero_sub, norm_neg] at he
  nlinarith

section Normalisation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem normalize_complex_norm (v : E) (hv : v ≠ 0) :
    ‖(‖v‖ : ℂ)⁻¹ • v‖ = 1 := by
  simp [norm_smul, norm_ne_zero_iff.mpr hv]

theorem normalize_complex_difference_weighted (v z : E) (hv : v ≠ 0) (hz : z ≠ 0) :
    ‖(‖z‖ : ℂ)⁻¹ • z - (‖v‖ : ℂ)⁻¹ • v‖ * ‖v‖ ≤ 2 * ‖z - v‖ := by
  have ha : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
  have hb : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  have hid : (‖v‖ : ℂ) • ((‖z‖ : ℂ)⁻¹ • z - (‖v‖ : ℂ)⁻¹ • v) =
      (((‖v‖ - ‖z‖ : ℝ) : ℂ)) • ((‖z‖ : ℂ)⁻¹ • z) + (z - v) := by
    rw [Complex.ofReal_sub]
    simp only [smul_sub, sub_smul, smul_smul, sub_mul, mul_inv_cancel₀ ha,
      mul_inv_cancel₀ hb, one_smul]
    module
  have ht := norm_add_le ((((‖v‖ - ‖z‖ : ℝ) : ℂ)) • ((‖z‖ : ℂ)⁻¹ • z)) (z - v)
  rw [← hid] at ht
  simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg v)] at ht
  have hnorm : ‖(‖z‖ : ℂ)⁻¹‖ * ‖z‖ = 1 := by
    simpa only [norm_smul] using normalize_complex_norm z hz
  rw [hnorm, mul_one] at ht
  have hre : |‖v‖ - ‖z‖| ≤ ‖z - v‖ := by
    simpa only [norm_sub_rev] using abs_norm_sub_norm_le v z
  nlinarith

end Normalisation

@[expose] noncomputable def qrRoundedNormalize (b : ℕ) {n : ℕ}
    (v : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  qrRoundVector b ((qrRoundedNorm b (List.ofFn (ofLp v)) : ℂ)⁻¹ • v)

theorem qrRoundedNormalize_error (b : ℕ) (hb : 2 ≤ b) {n : ℕ}
    (v : EuclideanSpace ℂ (Fin n)) (hv : v ≠ 0)
    (hsmall : (n : ℝ) * roundingUnit b ≤ 1 / 128) :
    ‖qrRoundedNormalize b v - (‖v‖ : ℂ)⁻¹ • v‖ ≤ 32 * (n : ℝ) * roundingUnit b := by
  let r := qrRoundedNorm b (List.ofFn (ofLp v))
  let u := roundingUnit b
  have hn : 1 ≤ n := by
    by_contra hh
    have hn0 : n = 0 := by omega
    subst n
    exact hv (Subsingleton.elim _ _)
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hu : 0 ≤ u := (roundingUnit_pos b).le
  have hmu : u ≤ (n : ℝ) * u := by nlinarith
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hrnonneg : 0 ≤ r := qrRoundedNorm_nonneg b hb _
  have hnerr : |r - ‖v‖| ≤ 16 * (n : ℝ) * u * ‖v‖ := by
    simpa only [euclideanNorm_ofLp] using
      qrRoundedNorm_ofFn_error b hb (ofLp v) (hsmall.trans (by norm_num))
  have hrlower : 3 / 4 * ‖v‖ ≤ r := by
    have hlo := (abs_le.mp hnerr).1
    have hw := mul_le_mul_of_nonneg_right hsmall hvpos.le
    nlinarith
  have hrpos : 0 < r := by nlinarith
  have hrne : r ≠ 0 := ne_of_gt hrpos
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hrne
  have hvc : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hvpos
  let y := (r : ℂ)⁻¹ • v
  have hynorm : ‖y‖ * r = ‖v‖ := by
    simp only [y, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos]
    field_simp
  have hexact : ‖y - (‖v‖ : ℂ)⁻¹ • v‖ * r = |r - ‖v‖| := by
    have hid : (r : ℂ) • (y - (‖v‖ : ℂ)⁻¹ • v) =
        (((‖v‖ - r) / ‖v‖ : ℝ) : ℂ) • v := by
      have hc : (((‖v‖ - r) / ‖v‖ : ℝ) : ℂ) =
          1 - (r : ℂ) * (‖v‖ : ℂ)⁻¹ := by
        push_cast
        field_simp
      rw [hc]
      dsimp [y]
      ext i
      change (r : ℂ) * ((r : ℂ)⁻¹ * v i - (‖v‖ : ℂ)⁻¹ * v i) =
        (1 - (r : ℂ) * (‖v‖ : ℂ)⁻¹) * v i
      field_simp
    have hnorm := congrArg norm hid
    simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos,
      abs_div, abs_of_pos hvpos] at hnorm
    have hc : |‖v‖ - r| / ‖v‖ * ‖v‖ = |‖v‖ - r| := div_mul_cancel₀ _ (ne_of_gt hvpos)
    rw [hc, abs_sub_comm] at hnorm
    simpa only [mul_comm] using hnorm
  have hround := mul_le_mul_of_nonneg_right (qrRoundVector_error b hb y) hrpos.le
  have hround' : ‖qrRoundVector b y - y‖ * r ≤ u * ‖v‖ := by
    simpa only [mul_assoc, hynorm] using hround
  have htri := norm_add_le (qrRoundVector b y - y) (y - (‖v‖ : ℂ)⁻¹ • v)
  rw [sub_add_sub_cancel] at htri
  have hw := mul_le_mul_of_nonneg_right htri hrpos.le
  have he : ‖qrRoundVector b y - (‖v‖ : ℂ)⁻¹ • v‖ * r ≤
      17 * (n : ℝ) * u * ‖v‖ := by
    have hweighted := mul_le_mul_of_nonneg_right hmu hvpos.le
    nlinarith [hw, hround', hexact, hnerr, hweighted]
  have htarget := mul_le_mul_of_nonneg_left hrlower (by positivity : 0 ≤ 32 * (n : ℝ) * u)
  have hcoeff : 17 * (n : ℝ) * u * ‖v‖ ≤ 32 * (n : ℝ) * u * r := by nlinarith
  change ‖qrRoundVector b y - (‖v‖ : ℂ)⁻¹ • v‖ ≤ 32 * (n : ℝ) * u
  nlinarith [he, hcoeff]

theorem qrRoundedNorm_ofFn_zero_iff (b : ℕ) (hb : 2 ≤ b) {n : ℕ}
    (x : EuclideanSpace ℂ (Fin n)) :
    qrRoundedNorm b (List.ofFn (ofLp x)) = 0 ↔ x = 0 := by
  rw [qrRoundedNorm_eq_zero_iff b hb]
  constructor
  · intro h
    ext i
    exact h (x i) (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · intro h
    simp [h]

/-- The zero active column is skipped. Every other column is normalised
using two finite norm calls and componentwise rounded real divisions. -/
@[expose] noncomputable def qrRoundedHouseholderUnit (b : ℕ) {n : ℕ}
    (k : Fin n) (x : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  if qrRoundedNorm b (List.ofFn (ofLp x)) = 0 then 0
  else qrRoundedNormalize b (qrRoundedHouseholderVector b k x)

theorem qrRoundedHouseholderUnit_zero (b : ℕ) (hb : 2 ≤ b) {n : ℕ} (k : Fin n) :
    qrRoundedHouseholderUnit b k (0 : EuclideanSpace ℂ (Fin n)) = 0 := by
  simp [qrRoundedHouseholderUnit, qrRoundedNorm_ofFn_zero_iff b hb]

theorem qrRoundedHouseholderUnit_error (b : ℕ) (hb : 2 ≤ b) {n : ℕ}
    (k : Fin n) (x : EuclideanSpace ℂ (Fin n)) (hx : x ≠ 0)
    (hsmall : (n : ℝ) * roundingUnit b ≤ 1 / 128) :
    ‖qrRoundedHouseholderUnit b k x -
      householderUnitVector (PiLp.single 2 k (1 : ℂ)) x‖ ≤
      256 * (n : ℝ) * roundingUnit b := by
  have hu : 0 ≤ roundingUnit b := (roundingUnit_pos b).le
  let v := householderVector (PiLp.single 2 k (1 : ℂ)) x
  let z := qrRoundedHouseholderVector b k x
  have hv : v ≠ 0 := householderVector_ne_zero _ x (by simp) hx
  have hz : z ≠ 0 := qrRoundedHouseholderVector_ne_zero b hb k x hx hsmall
  have he : ‖z - v‖ ≤ 64 * (n : ℝ) * roundingUnit b * ‖x‖ :=
    qrRoundedHouseholderVector_error b hb k x hsmall
  have hl : ‖x‖ ≤ ‖v‖ := householderVector_norm_lower _ x (by simp)
  have hn := normalize_complex_difference_weighted v z hv hz
  have hmul := mul_le_mul_of_nonneg_left hl
    (by positivity : 0 ≤ 128 * (n : ℝ) * roundingUnit b)
  have hvpos := norm_pos_iff.mpr hv
  have hnorm : ‖(‖z‖ : ℂ)⁻¹ • z - (‖v‖ : ℂ)⁻¹ • v‖ ≤
      128 * (n : ℝ) * roundingUnit b := by nlinarith [hn, he, hmul]
  have hround := qrRoundedNormalize_error b hb z hz hsmall
  have htri := norm_add_le
    (qrRoundedNormalize b z - (‖z‖ : ℂ)⁻¹ • z)
    ((‖z‖ : ℂ)⁻¹ • z - (‖v‖ : ℂ)⁻¹ • v)
  rw [sub_add_sub_cancel] at htri
  have hzero : qrRoundedNorm b (List.ofFn (ofLp x)) ≠ 0 :=
    (qrRoundedNorm_ofFn_zero_iff b hb x).not.mpr hx
  rw [qrRoundedHouseholderUnit, ite_eq_right hzero]
  change ‖qrRoundedNormalize b z - (‖v‖ : ℂ)⁻¹ • v‖ ≤ _
  have hmu : 0 ≤ (n : ℝ) * roundingUnit b := by positivity
  nlinarith [htri, hround, hnorm]

end SchurFormal
