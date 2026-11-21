module

public import Schur.HouseholderReflector
public import Schur.DotProduct
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

/-! A finite rounded reflector application. The dot product is accumulated
left to right. Doubling the scalar coefficient is an exact binary shift. -/

public section

namespace SchurFormal

open WithLp
open scoped BigOperators ComplexConjugate

theorem qrDotWeight_cauchy {n : ℕ} (w y : EuclideanSpace ℂ (Fin n)) :
    (∑ i, ‖w i‖ * ‖y i‖) ≤ ‖w‖ * ‖y‖ := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun i : Fin n => ‖w i‖) (fun i : Fin n => ‖y i‖)
  rw [← EuclideanSpace.norm_sq_eq w, ← EuclideanSpace.norm_sq_eq y,
    Real.sqrt_sq_eq_abs, Real.sqrt_sq_eq_abs,
    abs_of_nonneg (norm_nonneg w), abs_of_nonneg (norm_nonneg y)] at h
  exact h

theorem qrExactDot_reverse (xs : List (ℂ × ℂ)) : exactDot xs.reverse = exactDot xs := by
  simp [exactDot_eq_sum, List.map_reverse]

theorem qrDotWeight_reverse (xs : List (ℂ × ℂ)) : dotWeight xs.reverse = dotWeight xs := by
  simp [dotWeight_eq_sum, List.map_reverse]

@[expose] noncomputable def qrRoundedInner (b : ℕ) {n : ℕ}
    (w y : EuclideanSpace ℂ (Fin n)) : ℂ :=
  roundedDot b ((List.ofFn (fun i => (conj (w i), y i))).reverse)

theorem qrRoundedInner_error (b : ℕ) (hb : 2 ≤ b) {n : ℕ}
    (w y : EuclideanSpace ℂ (Fin n))
    (hsmall : (n : ℝ) * roundingUnit b ≤ 1 / 4) :
    ‖qrRoundedInner b w y - inner ℂ w y‖ ≤
      16 * (n : ℝ) * roundingUnit b * ‖w‖ * ‖y‖ := by
  have he := roundedDot_error b hb
    ((List.ofFn (fun i => (conj (w i), y i))).reverse)
    (by simpa using hsmall)
  have hExact : exactDot ((List.ofFn (fun i => (conj (w i), y i))).reverse) =
      inner ℂ w y := by
    rw [qrExactDot_reverse, exactDot_ofFn]
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hWeight : dotWeight ((List.ofFn (fun i => (conj (w i), y i))).reverse) ≤
      ‖w‖ * ‖y‖ := by
    rw [qrDotWeight_reverse, dotWeight_ofFn]
    simpa using qrDotWeight_cauchy w y
  rw [hExact] at he
  simp only [List.length_reverse, List.length_ofFn] at he
  have hu : 0 ≤ roundingUnit b := (roundingUnit_pos b).le
  have hweighted := mul_le_mul_of_nonneg_left hWeight
    (by positivity : 0 ≤ 16 * (n : ℝ) * roundingUnit b)
  simpa only [qrRoundedInner, mul_assoc] using he.trans hweighted

theorem qrVector_component_bound {n : ℕ} (e x : EuclideanSpace ℂ (Fin n))
    (α : ℝ) (hα : 0 ≤ α) (he : ∀ i, ‖e i‖ ≤ α * ‖x i‖) :
    ‖e‖ ≤ α * ‖x‖ := by
  have hs : ‖e‖ ^ 2 ≤ (α * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    simpa only [mul_pow] using
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hα (norm_nonneg _))).mpr (he i)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hα (norm_nonneg _))).mp hs

@[expose] noncomputable def qrRoundedVectorMul (b : ℕ) {n : ℕ}
    (w : EuclideanSpace ℂ (Fin n)) (c : ℂ) : EuclideanSpace ℂ (Fin n) :=
  toLp 2 (fun i => roundComplexMul b (w i) c)

theorem qrRoundedVectorMul_error (b : ℕ) (hb : 2 ≤ b) {n : ℕ}
    (w : EuclideanSpace ℂ (Fin n)) (c : ℂ) :
    ‖qrRoundedVectorMul b w c - c • w‖ ≤ 4 * roundingUnit b * ‖w‖ * ‖c‖ := by
  have hu : 0 ≤ roundingUnit b := (roundingUnit_pos b).le
  have he : ∀ i : Fin n, ‖(qrRoundedVectorMul b w c - c • w) i‖ ≤
      (4 * roundingUnit b * ‖c‖) * ‖w i‖ := by
    intro i
    change ‖roundComplexMul b (w i) c - c * w i‖ ≤ _
    have h := roundComplexMul_error b hb (w i) c
    rw [mul_comm c (w i)]
    nlinarith
  have h := qrVector_component_bound (qrRoundedVectorMul b w c - c • w) w
    (4 * roundingUnit b * ‖c‖) (by positivity) he
  nlinarith

@[expose] noncomputable def qrRoundedReflectorApply (b : ℕ) {n : ℕ}
    (w y : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  qrRoundVector b (y - qrRoundedVectorMul b w (2 * qrRoundedInner b w y))

theorem qrRoundedReflectorApply_error (b : ℕ) (hb : 2 ≤ b) {n : ℕ}
    (hn : 1 ≤ n) (w y : EuclideanSpace ℂ (Fin n)) (hw : ‖w‖ ≤ 5 / 4)
    (hsmall : (n : ℝ) * roundingUnit b ≤ 1 / 1024) :
    ‖qrRoundedReflectorApply b w y - qrReflectorMap w y‖ ≤
      128 * (n : ℝ) * roundingUnit b * ‖y‖ := by
  let u := roundingUnit b
  let d := qrRoundedInner b w y
  let c := 2 * d
  let p := qrRoundedVectorMul b w c
  have hu : 0 ≤ u := (roundingUnit_pos b).le
  have hnreal : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmu : u ≤ (n : ℝ) * u := by nlinarith
  have husmall : u ≤ 1 / 1024 := hmu.trans hsmall
  have hy : 0 ≤ ‖y‖ := norm_nonneg y
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hWY : ‖w‖ * ‖y‖ ≤ 5 / 4 * ‖y‖ := mul_le_mul_of_nonneg_right hw hy
  have he : ‖d - inner ℂ w y‖ ≤ 16 * (n : ℝ) * u * ‖w‖ * ‖y‖ :=
    qrRoundedInner_error b hb w y (hsmall.trans (by norm_num))
  have hi := norm_inner_le_norm (𝕜 := ℂ) w y
  have hsmallW := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hw0 hy)
  have hd : ‖d‖ ≤ 2 * ‖y‖ := by
    have ht := norm_add_le (d - inner ℂ w y) (inner ℂ w y)
    rw [sub_add_cancel] at ht
    nlinarith [ht, he, hi, hsmallW, hWY]
  have hc : ‖c‖ ≤ 4 * ‖y‖ := by
    have hnorm : ‖c‖ = 2 * ‖d‖ := by simp [c]
    nlinarith
  have hWc : ‖w‖ * ‖c‖ ≤ 5 * ‖y‖ := by
    have h := mul_le_mul hw hc (norm_nonneg c) (by norm_num : (0 : ℝ) ≤ 5 / 4)
    nlinarith
  have heP : ‖p - c • w‖ ≤ 20 * u * ‖y‖ := by
    have h := qrRoundedVectorMul_error b hb w c
    have hbnd := mul_le_mul_of_nonneg_left hWc (by positivity : 0 ≤ 4 * u)
    change ‖p - c • w‖ ≤ _ at h
    nlinarith
  have hp : ‖p‖ ≤ 6 * ‖y‖ := by
    have ht := norm_add_le (p - c • w) (c • w)
    rw [sub_add_cancel, norm_smul] at ht
    have hs := mul_le_mul_of_nonneg_right husmall hy
    nlinarith [ht, heP, hWc, hs]
  have heAdd : ‖qrRoundVector b (y - p) - (y - p)‖ ≤ 7 * u * ‖y‖ := by
    have ht := norm_sub_le y p
    have hn : ‖y - p‖ ≤ 7 * ‖y‖ := by linarith
    have h := (qrRoundVector_error b hb (y - p)).trans
      (mul_le_mul_of_nonneg_left hn hu)
    nlinarith
  have he20 : ‖d - inner ℂ w y‖ ≤ 20 * (n : ℝ) * u * ‖y‖ := by
    have hwgt := mul_le_mul_of_nonneg_left hWY
      (by positivity : 0 ≤ 16 * (n : ℝ) * u)
    nlinarith [he, hwgt]
  have heDot : ‖(2 * (inner ℂ w y - d)) • w‖ ≤ 50 * (n : ℝ) * u * ‖y‖ := by
    have h := mul_le_mul he20 hw hw0
      (by positivity : 0 ≤ 20 * (n : ℝ) * u * ‖y‖)
    simp only [norm_smul, norm_mul, norm_sub_rev] 
    norm_num only [Complex.norm_ofNat]
    nlinarith
  have hid : y - c • w - qrReflectorMap w y = (2 * (inner ℂ w y - d)) • w := by
    simp [qrReflectorMap, InnerProductSpace.rankOne_apply, c]
    module
  have htotal : qrRoundVector b (y - p) - qrReflectorMap w y =
      (qrRoundVector b (y - p) - (y - p)) + (c • w - p) +
        (y - c • w - qrReflectorMap w y) := by module
  have ht1 := norm_add_le (qrRoundVector b (y - p) - (y - p)) (c • w - p)
  have ht2 := norm_add_le ((qrRoundVector b (y - p) - (y - p)) + (c • w - p))
    (y - c • w - qrReflectorMap w y)
  rw [← htotal, hid] at ht2
  rw [norm_sub_rev (c • w) p] at ht1
  have hwgt := mul_le_mul_of_nonneg_right hmu hy
  change ‖qrRoundVector b (y - p) - qrReflectorMap w y‖ ≤ _
  nlinarith [ht1, ht2, heP, heAdd, heDot, hwgt]

@[expose] noncomputable def qrRoundedHouseholderApply (b : ℕ) {n : ℕ}
    (k : Fin n) (x y : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n) :=
  if qrRoundedNorm b (List.ofFn (ofLp x)) = 0 then y
  else qrRoundedReflectorApply b (qrRoundedHouseholderUnit b k x) y

theorem qrRoundedHouseholderApply_error (b : ℕ) (hb : 2 ≤ b) {n : ℕ}
    (k : Fin n) (x y : EuclideanSpace ℂ (Fin n))
    (hsmall : (n : ℝ) * roundingUnit b ≤ 1 / 1024) :
    ‖qrRoundedHouseholderApply b k x y -
      exactHouseholder (householderUnitVector (PiLp.single 2 k (1 : ℂ)) x) y‖ ≤
      4096 * (n : ℝ) * roundingUnit b * ‖y‖ := by
  have hu : 0 ≤ roundingUnit b := (roundingUnit_pos b).le
  by_cases hx : x = 0
  · simp [hx, qrRoundedHouseholderApply, qrRoundedNorm_ofFn_zero_iff b hb,
      householderUnitVector_zero, exactHouseholder_zero,
      mul_nonneg (mul_nonneg (by positivity : 0 ≤ 4096 * (n : ℝ)) hu) (norm_nonneg y)]
  · let z := qrRoundedHouseholderUnit b k x
    let w := householderUnitVector (PiLp.single 2 k (1 : ℂ)) x
    have hn : 1 ≤ n := by have h := k.isLt; omega
    have hw : ‖w‖ = 1 := householderUnitVector_norm _ x (by simp) hx
    have he : ‖z - w‖ ≤ 256 * (n : ℝ) * roundingUnit b :=
      qrRoundedHouseholderUnit_error b hb k x hx (hsmall.trans (by norm_num))
    have hz : ‖z‖ ≤ 5 / 4 := by
      have ht := norm_add_le (z - w) w
      rw [sub_add_cancel, hw] at ht
      nlinarith
    have hlocal := qrRoundedReflectorApply_error b hb hn z y hz hsmall
    have href := qrRoundedHouseholder_reflector_error b hb k x hx hsmall
    have hmap := (qrReflectorMap z - qrReflectorMap w).le_opNorm y
    have hpoint : ‖qrReflectorMap z y - qrReflectorMap w y‖ ≤
        2048 * (n : ℝ) * roundingUnit b * ‖y‖ := by
      have hweighted := mul_le_mul_of_nonneg_right href (norm_nonneg y)
      simpa only [sub_apply] using hmap.trans hweighted
    rw [qrReflectorMap_unit_apply w y hw] at hpoint
    have htri := norm_add_le (qrRoundedReflectorApply b z y - qrReflectorMap z y)
      (qrReflectorMap z y - qrReflectorMap w y)
    rw [sub_add_sub_cancel, qrReflectorMap_unit_apply w y hw] at htri
    have hzero : qrRoundedNorm b (List.ofFn (ofLp x)) ≠ 0 :=
      (qrRoundedNorm_ofFn_zero_iff b hb x).not.mpr hx
    rw [qrRoundedHouseholderApply, ite_eq_right hzero]
    change ‖qrRoundedReflectorApply b z y - exactHouseholder w y‖ ≤ _
    have hnonneg : 0 ≤ (n : ℝ) * roundingUnit b * ‖y‖ := by positivity
    nlinarith [hlocal, hpoint, htri]

end SchurFormal
