module

public import Schur.ConcreteNewtonStep

/-! The actual rounded projector construction uses the projector row of the
printed precision table. Binary halving is proved exact after the rounded sum. -/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace SchurFormal.ComputedProjector

set_option backward.isDefEq.respectTransparency false

open MatrixNewton

@[expose] noncomputable def negativeProjector {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ) :=
  similarDiagonal V (fun i => if 0 < (lam i).re then 0 else 1)

theorem negativeProjector_eq_half {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ) :
    negativeProjector V lam = (1 / 2 : ℂ) • (1 - referenceSign V lam) := by
  unfold negativeProjector referenceSign
  rw [← similarDiagonal_one V, ← similarDiagonal_sub, ← similarDiagonal_smul]
  congr 1
  funext i
  by_cases h : 0 < (lam i).re <;> simp [h] <;> norm_num

theorem negativeProjector_idempotent {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ) :
    negativeProjector V lam * negativeProjector V lam = negativeProjector V lam := by
  unfold negativeProjector
  rw [similarDiagonal_mul]
  congr 1
  funext i
  by_cases h : 0 < (lam i).re <;> simp [h]

theorem negativeProjector_commutes {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ) :
    similarDiagonal V lam * negativeProjector V lam = negativeProjector V lam * similarDiagonal V lam := by
  unfold negativeProjector
  rw [similarDiagonal_mul, similarDiagonal_mul]
  congr 1
  funext i
  exact mul_comm _ _

theorem negativeProjector_norm_le {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ) (K : ℝ)
    (hV : spectralNorm (V : Matrix (Fin m) (Fin m) ℂ) *
      spectralNorm ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ K) :
    spectralNorm (negativeProjector V lam) ≤ K := by
  have ht := spectralNorm_similarDiagonal_le V (fun i => if 0 < (lam i).re then 0 else 1)
    K 1 zero_le_one hV (fun i => by split_ifs <;> norm_num)
  simpa only [negativeProjector, mul_one] using ht

theorem referenceSign_norm_le {m : ℕ}
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ) (K : ℝ)
    (hV : spectralNorm (V : Matrix (Fin m) (Fin m) ℂ) *
      spectralNorm ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ K) :
    spectralNorm (referenceSign V lam) ≤ K := by
  have ht := spectralNorm_similarDiagonal_le V (fun i => if 0 < (lam i).re then 1 else -1)
    K 1 zero_le_one hV (fun i => by split_ifs <;> norm_num)
  simpa only [referenceSign, mul_one] using ht

@[expose] noncomputable def roundedProjector (b : ℕ) {m : ℕ}
    (Y : Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  roundMatrix b ((1 / 2 : ℂ) • roundedMatrixAdd b 1 (-Y))

theorem roundedProjector_eq_half (b : ℕ) (hb : 2 ≤ b) {m : ℕ}
    (Y : Matrix (Fin m) (Fin m) ℂ) :
    roundedProjector b Y = (1 / 2 : ℂ) • roundedMatrixAdd b 1 (-Y) := by
  ext i j
  exact roundComplex_half_rounded_exact b hb ((1 + -Y) i j)

/-- This is the actual projector row q <= tau/[4(K+1)], with the common
C0=2^20 arithmetic coefficient and no stronger precision assumption. -/
theorem roundedProjector_error (b : ℕ) (hb : 2 ≤ b) {m : ℕ} (hm : 1 ≤ m)
    (V : (Matrix (Fin m) (Fin m) ℂ)ˣ) (lam : Fin m → ℂ)
    (Y : Matrix (Fin m) (Fin m) ℂ) (K q tau : ℝ)
    (hK : 1 ≤ K) (htau0 : 0 < tau) (htau1 : tau < 1)
    (hV : spectralNorm (V : Matrix (Fin m) (Fin m) ℂ) *
      spectralNorm ((V : Matrix (Fin m) (Fin m) ℂ)⁻¹) ≤ K)
    (hkernel : (2 : ℝ) ^ 20 * (m : ℝ) ^ 6 * roundingUnit b ≤ q)
    (hprojector : q ≤ tau / (4 * (K + 1)))
    (hsign : spectralNorm (Y - referenceSign V lam) < tau / 2) :
    spectralNorm (roundedProjector b Y - negativeProjector V lam) < tau / 2 := by
  let : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hu : 0 ≤ roundingUnit b := (roundingUnit_pos b).le
  have hq0 : 0 ≤ q := (by positivity : 0 ≤ (2 : ℝ) ^ 20 * (m : ℝ) ^ 6 * roundingUnit b).trans hkernel
  have hSn := referenceSign_norm_le V lam K hV
  have hYn : spectralNorm Y ≤ K + 1 := by
    have ht := spectralNorm_add_le (Y - referenceSign V lam) (referenceSign V lam)
    have heq : Y - referenceSign V lam + referenceSign V lam = Y := by abel
    rw [heq] at ht
    linarith
  have hneg : spectralNorm (-Y) = spectralNorm Y := by simp only [spectralNorm_eq_l2_opNorm, norm_neg]
  have hAdd := matrixAdditionKernelBound hm b hb (1 : Matrix (Fin m) (Fin m) ℂ) (-Y)
  rw [spectralNorm_one, hneg] at hAdd
  have hAddq : spectralNorm (roundedMatrixAdd b 1 (-Y) - (1 + -Y)) ≤ q * (2 * (K + 1)) := by
    calc
      _ ≤ q * (1 + spectralNorm Y) := hAdd.trans
        (mul_le_mul_of_nonneg_right hkernel (by linarith [spectralNorm_nonneg Y]))
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hq0
  have hrow : q * (4 * (K + 1)) ≤ tau := (le_div_iff₀ (by linarith)).mp hprojector
  have hAddtau : spectralNorm (roundedMatrixAdd b 1 (-Y) - (1 + -Y)) ≤ tau / 2 := by
    nlinarith
  have hid : roundedProjector b Y - negativeProjector V lam =
      (1 / 2 : ℂ) • ((roundedMatrixAdd b 1 (-Y) - (1 + -Y)) + (referenceSign V lam - Y)) := by
    rw [roundedProjector_eq_half b hb, negativeProjector_eq_half, ← smul_sub]
    congr 1
    abel
  have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
  rw [hid, spectralNorm_smul, hhalf]
  have ht := spectralNorm_add_le (roundedMatrixAdd b 1 (-Y) - (1 + -Y)) (referenceSign V lam - Y)
  have hrev : spectralNorm (referenceSign V lam - Y) = spectralNorm (Y - referenceSign V lam) := by
    simp only [spectralNorm_eq_l2_opNorm, norm_sub_rev]
  rw [hrev] at ht
  linarith

end SchurFormal.ComputedProjector
