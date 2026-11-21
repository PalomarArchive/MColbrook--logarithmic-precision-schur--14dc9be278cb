module

public import Schur.ProbabilityBudget
public import Schur.Rounding
public import Schur.ScalarCount

/-! Concrete dyadic selectors discharge the arithmetic choice hypotheses of
the five-term failure-budget lemma. This does not prove the five probabilistic
event estimates or a machine implementation of the selectors. -/

public section

namespace SchurFormal

@[expose] noncomputable def dyadicRootDown (x : ℝ) (k : ℕ) : ℝ :=
  (2 : ℝ) ^ Int.floor (Real.logb 2 x / (k : ℝ))

@[expose] noncomputable def dyadicRootUp (x : ℝ) (k : ℕ) : ℝ :=
  (2 : ℝ) ^ Nat.ceil (Real.logb 2 x / (k : ℝ))

theorem dyadicRootDown_pos (x : ℝ) (k : ℕ) : 0 < dyadicRootDown x k := by
  unfold dyadicRootDown
  positivity

theorem dyadicRootUp_pos (x : ℝ) (k : ℕ) : 0 < dyadicRootUp x k := by
  unfold dyadicRootUp
  positivity

theorem dyadicRootDown_power_le (x : ℝ) (hx : 0 < x) (k : ℕ) (hk : 0 < k) :
    dyadicRootDown x k ^ k ≤ x := by
  let e := Int.floor (Real.logb 2 x / (k : ℝ))
  have he := Int.floor_le (Real.logb 2 x / (k : ℝ))
  have hprod : (e : ℝ) * (k : ℝ) ≤ Real.logb 2 x :=
    (le_div_iff₀ (Nat.cast_pos.mpr hk)).mp he
  have hlog : ((e * (k : ℤ) : ℤ) : ℝ) ≤ Real.logb 2 x := by
    simpa only [Int.cast_mul, Int.cast_natCast] using hprod
  have hpow : (2 : ℝ) ^ (e * (k : ℤ)) ≤ x := by
    simpa only [Real.rpow_intCast] using
      (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hx).mp hlog
  simpa only [zpow_mul, zpow_natCast, dyadicRootDown, e] using hpow

theorem dyadicRootUp_power_ge (x : ℝ) (hx : 0 < x) (k : ℕ) (hk : 0 < k) :
    x ≤ dyadicRootUp x k ^ k := by
  let e := Nat.ceil (Real.logb 2 x / (k : ℝ))
  have he := Nat.le_ceil (Real.logb 2 x / (k : ℝ))
  have hprod : Real.logb 2 x ≤ (e : ℝ) * (k : ℝ) :=
    (div_le_iff₀ (Nat.cast_pos.mpr hk)).mp he
  have hc : Nat.ceil (Real.log x / Real.log 2) ≤ e * k := by
    apply Nat.ceil_le.mpr
    simpa only [Nat.cast_mul, Real.logb] using hprod
  calc
    x ≤ (2 : ℝ) ^ Nat.ceil (Real.log x / Real.log 2) := log2Ceil_power_bound x hx
    _ ≤ (2 : ℝ) ^ (e * k) := pow_le_pow_right₀ (by norm_num) hc
    _ = dyadicRootUp x k ^ k := by rw [pow_mul]; rfl

@[expose] noncomputable def confidenceEll (n : ℕ) (β : ℝ) : ℕ :=
  max 19 (Nat.ceil (Real.log (8 * (n : ℝ) ^ 3 / β) / Real.log 2))

@[expose] noncomputable def confidenceEndpoint (n : ℕ) (β : ℝ) : ℝ :=
  (2 : ℝ) ^ (-(confidenceEll n β : ℤ))

@[expose] noncomputable def confidenceCondition (n : ℕ) (γ β : ℝ) : ℝ :=
  dyadicRootUp (9 * (n : ℝ) ^ 3 / (γ ^ 2 * β)) 2

@[expose] noncomputable def confidenceGap (n : ℕ) (γ β : ℝ) : ℝ :=
  dyadicRootDown
    (β * γ ^ 8 / (576 * confidenceCondition n γ β ^ 8 * (n : ℝ) ^ 8)) 6

@[expose] noncomputable def confidenceMesh (n : ℕ) (β : ℝ) : ℝ :=
  dyadicRootUp (8 * (n : ℝ) / β) 1

@[expose] noncomputable def confidenceRange (n : ℕ) (β : ℝ) : ℝ :=
  dyadicRootDown (β / (n : ℝ) ^ 3) 2

theorem confidenceEndpoint_le (n : ℕ) (hn : 0 < n) (β : ℝ) (hβ : 0 < β) :
    confidenceEndpoint n β ≤ β / (8 * (n : ℝ) ^ 3) := by
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow : 8 * (n : ℝ) ^ 3 / β ≤ (2 : ℝ) ^ confidenceEll n β :=
    (log2Ceil_power_bound _ (by positivity)).trans
      (pow_le_pow_right₀ (by norm_num) (le_max_right _ _))
  unfold confidenceEndpoint
  rw [zpow_neg, zpow_natCast, ← one_div]
  apply (div_le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ confidenceEll n β)
    (by positivity : 0 < 8 * (n : ℝ) ^ 3)).mpr
  simpa only [one_mul, mul_comm] using (div_le_iff₀ hβ).mp hpow

theorem confidenceCondition_sufficient (n : ℕ) (hn : 0 < n)
    (γ β : ℝ) (hγ : 0 < γ) (hβ : 0 < β) :
    Real.sqrt (9 * (n : ℝ) ^ 3 / (γ ^ 2 * β)) ≤ confidenceCondition n γ β := by
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  apply Real.sqrt_le_iff.mpr
  exact ⟨(dyadicRootUp_pos _ _).le,
    dyadicRootUp_power_ge _ (by positivity) 2 (by norm_num)⟩

theorem confidenceGap_sufficient (n : ℕ) (hn : 0 < n)
    (γ β : ℝ) (hγ : 0 < γ) (hβ : 0 < β) :
    confidenceGap n γ β ^ 6 ≤
      β * γ ^ 8 / (576 * confidenceCondition n γ β ^ 8 * (n : ℝ) ^ 8) := by
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht : 0 < confidenceCondition n γ β := dyadicRootUp_pos _ _
  exact dyadicRootDown_power_le _ (by positivity) 6 (by norm_num)

theorem confidenceMesh_sufficient (n : ℕ) (hn : 0 < n)
    (β : ℝ) (hβ : 0 < β) : 8 * (n : ℝ) / β ≤ confidenceMesh n β := by
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  simpa only [pow_one, confidenceMesh] using dyadicRootUp_power_ge (8 * (n : ℝ) / β)
    (by positivity) 1 (by norm_num)

theorem confidenceRange_sufficient (n : ℕ) (hn : 0 < n)
    (β : ℝ) (hβ : 0 < β) : confidenceRange n β ^ 2 ≤ β / (n : ℝ) ^ 3 := by
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  exact dyadicRootDown_power_le _ (by positivity) 2 (by norm_num)

theorem concreteConfidenceBudget (n : ℕ) (hn : 0 < n) (γ h p : ℝ)
    (hγ : 0 < γ) (hh : 0 < h) (hp : 0 < p) :
    totalFailureBound (n : ℝ) γ
      (confidenceCondition n γ (p / 8)) (confidenceGap n γ (p / 8))
      (confidenceEndpoint n (p / 8)) (h * (p / 8) / (8 * (n : ℝ))) h
      (confidenceMesh n (p / 8)) (confidenceRange n (p / 8)) < p := by
  have hβ : 0 < p / 8 := by positivity
  exact (explicitTotalFailureBound _ _ _ _ _ _ _ _ _ p (Nat.cast_pos.mpr hn)
    hγ (dyadicRootUp_pos _ _) hh (dyadicRootUp_pos _ _) hp
    (confidenceCondition_sufficient n hn γ _ hγ hβ)
    (confidenceGap_sufficient n hn γ _ hγ hβ)
    (confidenceEndpoint_le n hn _ hβ) rfl
    (confidenceMesh_sufficient n hn _ hβ)
    (confidenceRange_sufficient n hn _ hβ)).2

theorem dyadicRootUp_ge_one (x : ℝ) (k : ℕ) : 1 ≤ dyadicRootUp x k := by
  unfold dyadicRootUp
  exact one_le_pow₀ (by norm_num)

theorem dyadicRootDown_le_one (x : ℝ) (hx : 0 < x) (hx1 : x ≤ 1)
    (k : ℕ) (hk : 0 < k) : dyadicRootDown x k ≤ 1 := by
  by_contra h
  have hr : 1 < dyadicRootDown x k := lt_of_not_ge h
  have hp : 1 < dyadicRootDown x k ^ k := one_lt_pow₀ hr (by omega)
  have hb := dyadicRootDown_power_le x hx k hk
  linarith

theorem confidenceGap_domain (n : ℕ) (hn : 0 < n) (γ β : ℝ)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    0 < confidenceGap n γ β ∧ confidenceGap n γ β ≤ 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have ht0 : 0 < confidenceCondition n γ β := dyadicRootUp_pos _ _
  have ht1 : 1 ≤ confidenceCondition n γ β := dyadicRootUp_ge_one _ _
  have hγ8 : γ ^ 8 ≤ 1 := pow_le_one₀ hγ.le hγ1
  have ht8 : 1 ≤ confidenceCondition n γ β ^ 8 := one_le_pow₀ ht1
  have hn8 : (1 : ℝ) ≤ (n : ℝ) ^ 8 := one_le_pow₀ hn1
  have hnum : β * γ ^ 8 ≤ 1 := by
    calc
      _ ≤ (1 : ℝ) * 1 := mul_le_mul hβ1 hγ8 (by positivity) (by norm_num)
      _ = 1 := by norm_num
  have hden : 1 ≤ 576 * confidenceCondition n γ β ^ 8 * (n : ℝ) ^ 8 := by
    have ht' : 1 ≤ 576 * confidenceCondition n γ β ^ 8 := by nlinarith
    have hh := mul_le_mul ht' hn8 (by norm_num : (0 : ℝ) ≤ 1) (by positivity)
    simpa only [one_mul] using hh
  refine ⟨dyadicRootDown_pos _ _, dyadicRootDown_le_one _ (by positivity) ?_ 6 (by norm_num)⟩
  exact (div_le_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hnum.trans hden)

theorem confidenceRange_domain (n : ℕ) (hn : 0 < n) (β : ℝ)
    (hβ : 0 < β) (hβ1 : β < 1) :
    0 < confidenceRange n β ∧ confidenceRange n β < 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1
  have hr0 : 0 < confidenceRange n β := dyadicRootDown_pos _ _
  have hpow := confidenceRange_sufficient n hn β hβ
  have hratio : β / (n : ℝ) ^ 3 < 1 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    simpa only [one_mul] using hβ1.trans_le hn3
  refine ⟨hr0, ?_⟩
  nlinarith [hpow.trans_lt hratio]

@[expose] noncomputable def confidenceAmplitude (δ VG : ℝ) : ℝ :=
  δ * (2 : ℝ) ^ (-(Nat.ceil (Real.log (16 * VG) / Real.log 2) : ℤ))

theorem confidenceAmplitude_budget (δ VG : ℝ) (hδ : 0 < δ) (hVG : 0 < VG) :
    0 < confidenceAmplitude δ VG ∧ confidenceAmplitude δ VG * VG ≤ δ / 16 := by
  refine ⟨by unfold confidenceAmplitude; positivity, ?_⟩
  have hpow := log2Ceil_power_bound (16 * VG) (by positivity)
  unfold confidenceAmplitude
  rw [zpow_neg, zpow_natCast]
  have hden : 0 < (2 : ℝ) ^ Nat.ceil (Real.log (16 * VG) / Real.log 2) := by positivity
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).mpr
  have hid : δ * ((2 : ℝ) ^ Nat.ceil (Real.log (16 * VG) / Real.log 2))⁻¹ * VG * 16 =
      δ * (16 * VG / (2 : ℝ) ^ Nat.ceil (Real.log (16 * VG) / Real.log 2)) := by ring
  rw [hid]
  have hratio : 16 * VG / (2 : ℝ) ^ Nat.ceil (Real.log (16 * VG) / Real.log 2) ≤ 1 :=
    (div_le_one hden).mpr hpow
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hratio hδ.le

/-- The upward selector is exactly the displayed integer-ceiling formula
whenever its argument is at least one. -/
theorem dyadicRootUp_eq_intCeil (x : ℝ) (hx : 1 ≤ x) (k : ℕ) :
    dyadicRootUp x k = (2 : ℝ) ^ Int.ceil (Real.logb 2 x / (k : ℝ)) := by
  have hlog : 0 ≤ Real.logb 2 x / (k : ℝ) :=
    div_nonneg (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hx) (Nat.cast_nonneg k)
  unfold dyadicRootUp
  rw [← zpow_natCast, Int.natCast_ceil_eq_ceil hlog]

/-- On the prescribed schedule domain, the condition selector equals the paper's formula. -/
theorem confidenceCondition_eq_intCeil (n : ℕ) (hn : 0 < n) (γ β : ℝ)
    (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) :
    confidenceCondition n γ β =
      (2 : ℝ) ^ Int.ceil (Real.logb 2 (9 * (n : ℝ) ^ 3 / (γ ^ 2 * β)) / 2) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn3 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1
  have hγ2 : γ ^ 2 ≤ 1 := pow_le_one₀ hγ.le hγ1
  have hden : γ ^ 2 * β ≤ 1 := by
    simpa only [one_mul] using mul_le_mul hγ2 hβ1 hβ.le (by norm_num : (0 : ℝ) ≤ 1)
  have hx : 1 ≤ 9 * (n : ℝ) ^ 3 / (γ ^ 2 * β) := by
    apply (le_div_iff₀ (by positivity : 0 < γ ^ 2 * β)).mpr
    nlinarith
  simpa only [confidenceCondition, Nat.cast_ofNat] using dyadicRootUp_eq_intCeil _ hx 2

/-- On the prescribed schedule domain, the grid selector equals the paper's formula. -/
theorem confidenceMesh_eq_intCeil (n : ℕ) (hn : 0 < n) (β : ℝ)
    (hβ : 0 < β) (hβ1 : β ≤ 1) :
    confidenceMesh n β = (2 : ℝ) ^ Int.ceil (Real.logb 2 (8 * (n : ℝ) / β)) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : 1 ≤ 8 * (n : ℝ) / β := by
    apply (le_div_iff₀ hβ).mpr
    nlinarith
  simpa only [confidenceMesh, Nat.cast_one, div_one] using dyadicRootUp_eq_intCeil _ hx 1

/-- The amplitude's natural ceiling agrees with the paper's integer ceiling. -/
theorem confidenceAmplitude_eq_intCeil (δ VG : ℝ) (hVG : 1 ≤ VG) :
    confidenceAmplitude δ VG =
      δ * (2 : ℝ) ^ (-Int.ceil (Real.log (16 * VG) / Real.log 2)) := by
  have hlog : 0 ≤ Real.log (16 * VG) / Real.log 2 := by
    apply div_nonneg
    · apply Real.log_nonneg
      linarith
    · exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  unfold confidenceAmplitude
  rw [Int.natCast_ceil_eq_ceil hlog]

/-- A power-of-two rounded request produces a power-of-two perturbation amplitude. -/
theorem confidenceAmplitude_powerTwo (d : ℕ) (VG : ℝ) :
    confidenceAmplitude ((2 : ℝ) ^ (-(d : ℤ))) VG =
      (2 : ℝ) ^ (-((d + Nat.ceil (Real.log (16 * VG) / Real.log 2) : ℕ) : ℤ)) := by
  unfold confidenceAmplitude
  rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  push_cast
  ring

end SchurFormal
