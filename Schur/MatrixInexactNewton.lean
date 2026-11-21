module

public import Schur.MatrixNewtonLipschitz
public import Schur.SignBudgets

/-! The actual uniform Newton bound supplies the analytic domain hypotheses
for inexact iteration. Local rounding bounds may be conditional on being
inside the invertible neighbourhood, so the proof is not circular. -/

public section

open scoped Matrix.Norms.L2Operator

namespace SchurFormal.MatrixNewtonHFC

theorem matrix_nearby_norm_and_inverse_bounds {n : ℕ} (hn : 0 < n)
    (X W : Matrix (Fin n) (Fin n) ℂ) (R : ℝ) (hR : 1 ≤ R)
    (hX : IsUnit X) (hXnorm : spectralNorm X ≤ R) (hXinv : spectralNorm X⁻¹ ≤ R)
    (hWX : spectralNorm (W - X) ≤ 1 / (4 * R)) :
    IsUnit W ∧ spectralNorm W ≤ 2 * R ∧ spectralNorm W⁻¹ ≤ 2 * R := by
  have hR0 : 0 < R := by linarith
  have hsmall : spectralNorm (W - X) ≤ 1 / (2 * R) := by
    refine hWX.trans ?_
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith : 2 * R ≤ 4 * R)
  obtain ⟨hu, hi⟩ := matrixNearbyInverseBound hn X W R hR0 hX hXinv hsmall
  have hrad : 1 / (4 * R) ≤ R := by
    apply (div_le_iff₀ (by positivity : 0 < 4 * R)).mpr
    nlinarith
  refine ⟨hu, ?_, hi⟩
  have hw : W = (W - X) + X := by abel
  calc
    _ ≤ spectralNorm (W - X) + spectralNorm X := by
      conv_lhs => rw [hw]
      exact spectralNorm_add_le _ _
    _ ≤ 2 * R := by linarith

theorem matrixNewton_inexact_domain_induction {n : ℕ} (hn : 0 < n)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (R0 a K : ℝ)
    (hR : 1 ≤ R0) (ha : 0 < a) (ha1 : a ≤ 1) (hK : 1 ≤ K)
    (hlamNorm : ∀ i, ‖lam i‖ ≤ R0) (hlamRe : ∀ i, a ≤ |(lam i).re|)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ K)
    (Y : ℕ → Matrix (Fin n) (Fin n) ℂ) (N : ℕ) (e : ℝ) (he : 0 ≤ e)
    (hsmall : e ≤ (1 / (4 * K * scalarOrbitBound R0 a)) /
      (4 * ((N : ℝ) + 1) * (4096 * K ^ 2 * (scalarOrbitBound R0 a) ^ 6) ^ 2))
    (h0 : spectralNorm (Y 0 - MatrixNewton.similarDiagonal V lam) ≤ e)
    (hstep : ∀ k, k < N → IsUnit (Y k) →
      spectralNorm (Y k - (MatrixNewton.matrixNewton^[k])
        (MatrixNewton.similarDiagonal V lam)) ≤ 1 / (4 * K * scalarOrbitBound R0 a) →
      spectralNorm (Y (k + 1) - MatrixNewton.matrixNewton (Y k)) ≤ e) :
    ∀ j, j ≤ N → IsUnit (Y j) ∧
      spectralNorm (Y j - (MatrixNewton.matrixNewton^[j])
        (MatrixNewton.similarDiagonal V lam)) ≤
          ((j : ℝ) + 1) * (4096 * K ^ 2 * (scalarOrbitBound R0 a) ^ 6) * e := by
  let B := scalarOrbitBound R0 a
  let L := 4096 * K ^ 2 * B ^ 6
  let ρ := 1 / (4 * K * B)
  let X := MatrixNewton.similarDiagonal V lam
  let f := @MatrixNewton.matrixNewton n
  have hB : 0 < B := scalarOrbitBound_pos R0 a hR ha
  have hB4 : 4 ≤ B := scalarOrbitBound_ge_four R0 a hR ha ha1
  have hK0 : 0 < K := by linarith
  have hL : 1 ≤ L := signLipschitz_ge_one K B hK (by linarith)
  have hL0 : 0 < L := by linarith
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hU : ∀ k r A D, dist A ((f^[k]) X) ≤ ρ →
      dist D ((f^[k]) X) ≤ ρ → dist ((f^[r]) A) ((f^[r]) D) ≤ L * dist A D := by
    intro k r A D hA hD
    simp only [dist_eq_norm, ← spectralNorm_eq_l2_opNorm] at hA hD ⊢
    exact (matrixNewton_uniform_perturbation hn V lam R0 a K hR ha ha1 hK
      hlamNorm hlamRe hV k A D hA hD r).2.2
  have hbudget : 4 * ((N : ℝ) + 1) * L ^ 2 * e ≤ ρ := by
    have hd : 0 < 4 * ((N : ℝ) + 1) * L ^ 2 := by positivity
    have ht := (le_div_iff₀ hd).mp hsmall
    nlinarith
  have hball_of_bound (j : ℕ) (hj : j ≤ N)
      (hb : spectralNorm (Y j - (f^[j]) X) ≤ ((j : ℝ) + 1) * L * e) :
      spectralNorm (Y j - (f^[j]) X) ≤ ρ := by
    have hcast : (j : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hj
    have hc : ((j : ℝ) + 1) * L * e ≤ ((N : ℝ) + 1) * L * e :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcast hL0.le) he
    have hprod : 0 ≤ ((N : ℝ) + 1) * L * e := by positivity
    have hs := mul_le_mul_of_nonneg_right hL hprod
    nlinarith
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have hprefix : ∀ k, k < j → dist (Y (k + 1)) (f (Y k)) ≤ e := by
      intro k hk
      have hkN : k ≤ N := by omega
      obtain ⟨hu, hb⟩ := ih k hk hkN
      have hball := hball_of_bound k hkN hb
      have ht := hstep k (by omega) hu hball
      simpa only [dist_eq_norm, ← spectralNorm_eq_l2_opNorm] using ht
    have hcast : (j : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hj
    have hsmallj : e ≤ ρ / (4 * ((j : ℝ) + 1) * L ^ 2) := by
      refine hsmall.trans (div_le_div_of_nonneg_left hρ.le (by positivity) ?_)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hcast (by norm_num : (0 : ℝ) ≤ 4)) (sq_nonneg L)
    have hb := localErrorInduction f X Y j L e ρ hL he hρ hsmallj
      (by simpa only [dist_eq_norm, ← spectralNorm_eq_l2_opNorm] using h0) hprefix hU j le_rfl
    simp only [dist_eq_norm, ← spectralNorm_eq_l2_opNorm] at hb
    refine ⟨?_, hb⟩
    exact MatrixNewton.matrixNewton_nearby_isUnit hn V lam R0 a K hR ha ha1 hK
      hlamNorm hlamRe hV j (Y j) (hball_of_bound j hj hb)

theorem matrixNewton_inexact_prescribed_count {n : ℕ} (hn : 0 < n)
    (V : (Matrix (Fin n) (Fin n) ℂ)ˣ) (lam : Fin n → ℂ) (R0 a K τ q : ℝ)
    (hR : 1 ≤ R0) (ha : 0 < a) (ha1 : a ≤ 1) (hK : 1 ≤ K)
    (hτ : 0 < τ) (hτ1 : τ < 1) (hq : 0 ≤ q)
    (hlamNorm : ∀ i, ‖lam i‖ ≤ R0) (hlamRe : ∀ i, a ≤ |(lam i).re|)
    (hV : spectralNorm (V : Matrix (Fin n) (Fin n) ℂ) *
      spectralNorm ((V : Matrix (Fin n) (Fin n) ℂ)⁻¹) ≤ K)
    (Y : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (hstable : q ≤ 1 / ((2 : ℝ) ^ 31 *
      ((scalarSignCountN (scalarOrbitBound R0 a) (scalarSignCountJ K τ) : ℝ) + 1) *
        K ^ 8 * (scalarOrbitBound R0 a) ^ 16))
    (haccurate : q ≤ τ / ((2 : ℝ) ^ 16 *
      ((scalarSignCountN (scalarOrbitBound R0 a) (scalarSignCountJ K τ) : ℝ) + 1) *
        K ^ 5 * (scalarOrbitBound R0 a) ^ 9))
    (h0 : spectralNorm (Y 0 - MatrixNewton.similarDiagonal V lam) ≤
      q * (K * scalarOrbitBound R0 a) ^ 3)
    (hstep : ∀ k, k < scalarSignCountN (scalarOrbitBound R0 a) (scalarSignCountJ K τ) →
      IsUnit (Y k) → spectralNorm (Y k - (MatrixNewton.matrixNewton^[k])
        (MatrixNewton.similarDiagonal V lam)) ≤ 1 / (4 * K * scalarOrbitBound R0 a) →
      spectralNorm (Y (k + 1) - MatrixNewton.matrixNewton (Y k)) ≤
        q * (K * scalarOrbitBound R0 a) ^ 3) :
    IsUnit (Y (scalarSignCountN (scalarOrbitBound R0 a) (scalarSignCountJ K τ))) ∧
      spectralNorm (Y (scalarSignCountN (scalarOrbitBound R0 a) (scalarSignCountJ K τ)) -
        MatrixNewton.referenceSign V lam) < τ / 2 := by
  let B := scalarOrbitBound R0 a
  let N := scalarSignCountN B (scalarSignCountJ K τ)
  have hB : 0 < B := scalarOrbitBound_pos R0 a hR ha
  have hK0 : 0 < K := by linarith
  have hs := signStabilityBudget N q K B hK0 hB hstable
  obtain ⟨hu, hb⟩ := matrixNewton_inexact_domain_induction hn V lam R0 a K hR ha ha1 hK
    hlamNorm hlamRe hV Y N (q * (K * B) ^ 3) (by positivity) hs h0 hstep N le_rfl
  have hacc := signAccuracyBudget N q K B τ hK0 hB haccurate
  have he := MatrixNewton.matrixNewton_prescribed_count V lam R0 a K τ hR ha ha1 hK
    hτ hτ1 hlamNorm hlamRe hV
  refine ⟨hu, ?_⟩
  have htri : spectralNorm (Y N - MatrixNewton.referenceSign V lam) ≤
      spectralNorm (Y N - (MatrixNewton.matrixNewton^[N]) (MatrixNewton.similarDiagonal V lam)) +
      spectralNorm ((MatrixNewton.matrixNewton^[N]) (MatrixNewton.similarDiagonal V lam) -
        MatrixNewton.referenceSign V lam) := by
    have hid : Y N - MatrixNewton.referenceSign V lam =
        (Y N - (MatrixNewton.matrixNewton^[N]) (MatrixNewton.similarDiagonal V lam)) +
        ((MatrixNewton.matrixNewton^[N]) (MatrixNewton.similarDiagonal V lam) -
          MatrixNewton.referenceSign V lam) := by abel
    rw [hid]
    exact spectralNorm_add_le _ _
  have hlocal := hb.trans hacc
  linarith

end SchurFormal.MatrixNewtonHFC
