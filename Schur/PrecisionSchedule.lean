module

public import Schur.SignBudgets
public import Schur.Model
public import Schur.DyadicRequests
public import Mathlib.Tactic

public section
namespace SchurFormal.PrecisionSchedule
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

structure Data where
  n : ℕ
  D : ℕ
  N : ℕ
  J : ℕ
  ell : ℕ
  mU : ℕ
  H : ℕ
  mG : ℕ
  sigma : ℝ
  nu : ℝ
  gamma : ℝ
  W : ℝ
  epsilon : ℝ
  K : ℝ
  VG : ℝ
  d : ℝ
  delta : ℝ
  tau : ℝ
  B : ℝ
  zeta : ℝ

structure Domain (p : Data) : Prop where
  order_positive : 0 < p.n
  depth_positive : 0 < p.D
  sigma_positive : 0 < p.sigma
  nu_positive : 0 < p.nu
  gamma_nonnegative : 0 ≤ p.gamma
  cutoff_nonnegative : 0 ≤ p.W
  epsilon_positive : 0 < p.epsilon
  condition_positive : 0 < p.K
  gaussian_positive : 0 < p.VG
  local_positive : 0 < p.d
  tolerance_positive : 0 < p.delta
  projector_positive : 0 < p.tau
  sign_positive : 0 < p.B
  sampling_positive : 0 < p.zeta

@[expose] noncomputable def accuracyRow (p : Data) (i : Fin 10) : ℝ :=
  match i.val with
  | 0 => 1 / 4
  | 1 => p.nu / (64 * p.sigma * (1 + p.gamma * p.W))
  | 2 => p.epsilon / (32 * p.K * p.VG)
  | 3 => p.d / (128 * p.sigma)
  | 4 => p.delta / (1024 * (p.D : ℝ))
  | 5 => 1 / (64 * (p.n : ℝ) * p.K)
  | 6 => p.tau / (4 * (p.K + 1))
  | 7 => 1 / (16 * (p.K * p.B) ^ 2)
  | 8 => 1 / ((2 : ℝ) ^ 31 * ((p.N : ℝ) + 1) * p.K ^ 8 * p.B ^ 16)
  | _ => p.tau / ((2 : ℝ) ^ 16 * ((p.N : ℝ) + 1) * p.K ^ 5 * p.B ^ 9)

theorem accuracyRow_positive (p : Data) (hp : Domain p) (i : Fin 10) :
    0 < accuracyRow p i := by
  rcases hp with ⟨hn, hD, hsigma, hnu, hgamma, hW, heps, hK, hVG, hd, hdelta, htau, hB, hzeta⟩
  fin_cases i <;> simp [accuracyRow] <;> positivity

@[expose] noncomputable def accuracySet (p : Data) : Finset ℝ := by
  classical
  exact Finset.univ.image (accuracyRow p)

theorem accuracySet_nonempty (p : Data) : (accuracySet p).Nonempty := by
  classical
  exact Finset.univ_nonempty.image (accuracyRow p)

@[expose] noncomputable def minimumAccuracy (p : Data) : ℝ :=
  (accuracySet p).min' (accuracySet_nonempty p)

theorem minimumAccuracy_le (p : Data) (i : Fin 10) :
    minimumAccuracy p ≤ accuracyRow p i := by
  classical
  exact Finset.min'_le (accuracySet p) _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)

theorem minimumAccuracy_positive (p : Data) (hp : Domain p) : 0 < minimumAccuracy p := by
  classical
  have hm := Finset.min'_mem (accuracySet p) (accuracySet_nonempty p)
  obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hm
  change accuracyRow p i = minimumAccuracy p at heq
  rw [← heq]
  exact accuracyRow_positive p hp i

@[expose] noncomputable def kernelBits (p : Data) : ℕ :=
  Nat.ceil (Real.log ((2 : ℝ) ^ 20 * (p.n : ℝ) ^ 6 / minimumAccuracy p) / Real.log 2)

@[expose] noncomputable def samplerBits (p : Data) : ℕ :=
  Nat.ceil (Real.log
    ((2 : ℝ) ^ 60 * ((p.ell : ℝ) + 1) ^ 2 * ((p.J : ℝ) + 1) ^ 2 /
      (p.zeta * dyadicValue p.ell)) / Real.log 2)

@[expose] noncomputable def coefficientBits (p : Data) : ℕ :=
  2 * Nat.ceil (Real.log (2 * (p.J : ℝ) + 2) / Real.log 2) + 2

@[expose] noncomputable def directBits (p : Data) : ℕ :=
  max (kernelBits p) (max (samplerBits p)
    (max (p.mU + 2) (max (coefficientBits p) (p.H + p.mG + 4))))

theorem directBits_bounds (p : Data) :
    kernelBits p ≤ directBits p ∧ samplerBits p ≤ directBits p ∧
      p.mU + 2 ≤ directBits p ∧ coefficientBits p ≤ directBits p ∧
      p.H + p.mG + 4 ≤ directBits p := by
  dsimp [directBits]
  omega

theorem directPrecision_rows (p : Data) (hp : Domain p) (b : ℕ) (hb : directBits p ≤ b)
    (i : Fin 10) :
    (2 : ℝ) ^ 20 * (p.n : ℝ) ^ 6 * (2 : ℝ) ^ (-(b : ℤ)) ≤ accuracyRow p i := by
  have hn : 0 < (p.n : ℝ) := Nat.cast_pos.mpr hp.order_positive
  have hA : 0 < (2 : ℝ) ^ 20 * (p.n : ℝ) ^ 6 := by positivity
  have hbits : kernelBits p ≤ b := (directBits_bounds p).1.trans hb
  have hq := precisionCeiling_sufficient _ _ hA (minimumAccuracy_positive p hp) b hbits
  exact hq.trans (minimumAccuracy_le p i)

theorem directPrecision_sampler (p : Data) (hp : Domain p) (b : ℕ) (hb : directBits p ≤ b) :
    (2 : ℝ) ^ (-(b : ℤ)) ≤
      p.zeta * dyadicValue p.ell /
        ((2 : ℝ) ^ 60 * ((p.ell : ℝ) + 1) ^ 2 * ((p.J : ℝ) + 1) ^ 2) := by
  have hA : 0 < (2 : ℝ) ^ 60 * ((p.ell : ℝ) + 1) ^ 2 * ((p.J : ℝ) + 1) ^ 2 := by positivity
  have ha : 0 < p.zeta * dyadicValue p.ell := by
    have hz := hp.sampling_positive
    dsimp [dyadicValue]
    positivity
  have hbits : samplerBits p ≤ b := (directBits_bounds p).2.1.trans hb
  have h := precisionCeiling_sufficient _ _ hA ha b hbits
  apply (le_div_iff₀ hA).mpr
  nlinarith [h]

theorem directPrecision_representation (p : Data) (b : ℕ) (hb : directBits p ≤ b) :
    2 ≤ b ∧ p.mU + 2 ≤ b ∧
      2 * Nat.ceil (Real.log (2 * (p.J : ℝ) + 2) / Real.log 2) + 2 ≤ b ∧
      p.H + p.mG + 4 ≤ b := by
  obtain ⟨hk, hs, hm, hc, hg⟩ := directBits_bounds p
  dsimp [coefficientBits] at hc
  omega

end SchurFormal.PrecisionSchedule
