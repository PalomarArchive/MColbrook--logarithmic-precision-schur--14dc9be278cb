module

public import Schur.SpectralNorm
public import Schur.ComplexRounding
public import Mathlib.Tactic

/-! Accumulation of the local reflector errors. The local inequalities are
premises of the abstract lemma and must be supplied by the concrete kernel. -/

public section

namespace SchurFormal

theorem qrPow_damped_le (a : ℝ) (ha : 0 ≤ a) (k : ℕ) (hsmall : (k : ℝ) * a ≤ 1) :
    (1 + a) ^ k * (1 - (k : ℝ) * a) ≤ 1 := by
  revert hsmall
  induction k with
  | zero => simp
  | succ k ih =>
    intro hsmall
    have hs : ((k : ℝ) + 1) * a ≤ 1 := by simpa using hsmall
    have hk : (k : ℝ) * a ≤ 1 := by nlinarith
    have hp : 0 ≤ (1 + a) ^ k := by positivity
    have hc : (1 + a) * (1 - ((k : ℝ) + 1) * a) ≤ 1 - (k : ℝ) * a := by
      nlinarith [sq_nonneg a, mul_nonneg (Nat.cast_nonneg k) (sq_nonneg a)]
    have hw := mul_le_mul_of_nonneg_left hc hp
    have hi := ih hk
    simp only [pow_succ, Nat.cast_add, Nat.cast_one]
    nlinarith [hw, hi]

theorem qrPow_remainder_le (a : ℝ) (ha : 0 ≤ a) (k : ℕ)
    (hsmall : (k : ℝ) * a ≤ 1 / 2) :
    (1 + a) ^ k - 1 ≤ 2 * (k : ℝ) * a := by
  have h := qrPow_damped_le a ha k (hsmall.trans (by norm_num))
  have hp : 0 ≤ (1 + a) ^ k := by positivity
  have hk : 0 ≤ (k : ℝ) * a := by positivity
  have hpow : (1 + a) ^ k ≤ 2 := by nlinarith
  have hw := mul_le_mul_of_nonneg_left hpow hk
  nlinarith

theorem qrKernel_geometric_bound (b m : ℕ) (hm : 1 ≤ m)
    (hkernel : (2 : ℝ) ^ 20 * (m : ℝ) ^ 6 * roundingUnit b ≤ 1 / 4) :
    (1 + 8192 * (m : ℝ) ^ 2 * roundingUnit b) ^ m - 1 ≤
      16384 * (m : ℝ) ^ 3 * roundingUnit b := by
  have hu : 0 ≤ roundingUnit b := (roundingUnit_pos b).le
  have hmreal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpow : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 6 :=
    pow_le_pow_right₀ hmreal (by decide : 3 ≤ 6)
  have hweighted := mul_le_mul_of_nonneg_right hpow hu
  norm_num only [pow_succ, pow_zero, one_mul] at hkernel
  have hsmall : (m : ℝ) * (8192 * (m : ℝ) ^ 2 * roundingUnit b) ≤ 1 / 2 := by
    nlinarith [hkernel, hweighted]
  have h := qrPow_remainder_le (8192 * (m : ℝ) ^ 2 * roundingUnit b)
    (by positivity) m hsmall
  nlinarith

theorem qrAccumulation_error {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (H S U : ℕ → Matrix (Fin n) (Fin n) ℂ) (a : ℝ) (ha : 0 ≤ a)
    (hS0 : S 0 = B) (hU0 : U 0 = 1)
    (hH : ∀ k, H k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hU : ∀ k, U (k + 1) = H k * U k)
    (hstep : ∀ k, spectralNorm (S (k + 1) - H k * S k) ≤ a * spectralNorm (S k)) :
    ∀ k, spectralNorm (S k - U k * B) ≤ ((1 + a) ^ k - 1) * spectralNorm B := by
  have hnorm : ∀ k, spectralNorm (U k * B) = spectralNorm B := by
    intro k
    induction k with
    | zero => simp [hU0]
    | succ k ih => rw [hU, Matrix.mul_assoc, spectralNorm_unitary_mul _ _ (hH k), ih]
  intro k
  induction k with
  | zero => simp [hS0, hU0, spectralNorm_zero]
  | succ k ih =>
    have hn : spectralNorm (S k) ≤ (1 + a) ^ k * spectralNorm B := by
      have ht := spectralNorm_add_le (S k - U k * B) (U k * B)
      rw [sub_add_cancel, hnorm k] at ht
      nlinarith
    have hlocal := (hstep k).trans (mul_le_mul_of_nonneg_left hn ha)
    have hid : S (k + 1) - U (k + 1) * B =
        (S (k + 1) - H k * S k) + H k * (S k - U k * B) := by
      rw [hU]
      noncomm_ring
    rw [hid]
    have ht := spectralNorm_add_le (S (k + 1) - H k * S k)
      (H k * (S k - U k * B))
    rw [spectralNorm_unitary_mul _ _ (hH k)] at ht
    simp only [pow_succ]
    nlinarith [ht, hlocal, ih]

theorem qrAccumulation_unitary {n : ℕ}
    (H U : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (hU0 : U 0 = 1) (hH : ∀ k, H k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hU : ∀ k, U (k + 1) = H k * U k) :
    ∀ k, U k ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  intro k
  induction k with
  | zero => rw [hU0]; exact (Matrix.unitaryGroup (Fin n) ℂ).one_mem
  | succ k ih => rw [hU]; exact (Matrix.unitaryGroup (Fin n) ℂ).mul_mem (hH k) ih

theorem qrAccumulation_kernel_error (b n : ℕ) (hn : 1 ≤ n)
    (B : Matrix (Fin n) (Fin n) ℂ) (H S U : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (hS0 : S 0 = B) (hU0 : U 0 = 1)
    (hH : ∀ k, H k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hU : ∀ k, U (k + 1) = H k * U k)
    (hstep : ∀ k, spectralNorm (S (k + 1) - H k * S k) ≤
      8192 * (n : ℝ) ^ 2 * roundingUnit b * spectralNorm (S k))
    (hkernel : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b ≤ 1 / 4) :
    spectralNorm (S n - U n * B) ≤
      16384 * (n : ℝ) ^ 3 * roundingUnit b * spectralNorm B := by
  have hu := (roundingUnit_pos b).le
  have he := qrAccumulation_error B H S U (8192 * (n : ℝ) ^ 2 * roundingUnit b)
    (by positivity) hS0 hU0 hH hU hstep n
  exact he.trans (mul_le_mul_of_nonneg_right (qrKernel_geometric_bound b n hn hkernel)
    (spectralNorm_nonneg B))

theorem qrKernel_geometric_bound4096 (b m : ℕ) (hm : 1 ≤ m)
    (hkernel : (2 : ℝ) ^ 20 * (m : ℝ) ^ 6 * roundingUnit b ≤ 1 / 4) :
    (1 + 4096 * (m : ℝ) ^ 2 * roundingUnit b) ^ m - 1 ≤
      8192 * (m : ℝ) ^ 3 * roundingUnit b := by
  have hu : 0 ≤ roundingUnit b := (roundingUnit_pos b).le
  have hmreal : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpow : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 6 :=
    pow_le_pow_right₀ hmreal (by decide : 3 ≤ 6)
  have hweighted := mul_le_mul_of_nonneg_right hpow hu
  norm_num only [pow_succ, pow_zero, one_mul] at hkernel
  have hsmall : (m : ℝ) * (4096 * (m : ℝ) ^ 2 * roundingUnit b) ≤ 1 / 2 := by
    nlinarith [hkernel, hweighted]
  have h := qrPow_remainder_le (4096 * (m : ℝ) ^ 2 * roundingUnit b)
    (by positivity) m hsmall
  nlinarith

theorem qrAccumulation_kernel_error4096 (b n : ℕ) (hn : 1 ≤ n)
    (B : Matrix (Fin n) (Fin n) ℂ) (H S U : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (hS0 : S 0 = B) (hU0 : U 0 = 1)
    (hH : ∀ k, H k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hU : ∀ k, U (k + 1) = H k * U k)
    (hstep : ∀ k, spectralNorm (S (k + 1) - H k * S k) ≤
      4096 * (n : ℝ) ^ 2 * roundingUnit b * spectralNorm (S k))
    (hkernel : (2 : ℝ) ^ 20 * (n : ℝ) ^ 6 * roundingUnit b ≤ 1 / 4) :
    spectralNorm (S n - U n * B) ≤
      8192 * (n : ℝ) ^ 3 * roundingUnit b * spectralNorm B := by
  have hu := (roundingUnit_pos b).le
  have he := qrAccumulation_error B H S U (4096 * (n : ℝ) ^ 2 * roundingUnit b)
    (by positivity) hS0 hU0 hH hU hstep n
  exact he.trans (mul_le_mul_of_nonneg_right (qrKernel_geometric_bound4096 b n hn hkernel)
    (spectralNorm_nonneg B))

end SchurFormal
