module

public import Schur.ConfidenceSchedule

public section

namespace SchurFormal.SelectorVM

set_option autoImplicit false

@[expose] noncomputable def rationalRootExponent (u v k : ℕ) : ℕ :=
  Nat.ceil (Real.logb 2 ((u : ℝ) / (v : ℝ)) / (k : ℝ))

theorem rationalRootExponent_le_iff (u v k e : ℕ)
    (hu : 0 < u) (hv : 0 < v) (hk : 0 < k) :
    rationalRootExponent u v k ≤ e ↔ u ≤ v * 2 ^ (k * e) := by
  have huR : 0 < (u : ℝ) := Nat.cast_pos.mpr hu
  have hvR : 0 < (v : ℝ) := Nat.cast_pos.mpr hv
  have hkR : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  rw [rationalRootExponent, Nat.ceil_le, div_le_iff₀ hkR,
    Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) (div_pos huR hvR)]
  have hexp : (e : ℝ) * (k : ℝ) = ((k * e : ℕ) : ℝ) := by push_cast; ring
  rw [hexp, Real.rpow_natCast, div_le_iff₀ hvR,
    mul_comm ((2 : ℝ) ^ (k * e)) (v : ℝ)]
  norm_cast

theorem rationalRootExponent_terminal (u v k : ℕ)
    (hu : 0 < u) (hv : 0 < v) (hk : 0 < k) :
    u ≤ v * (2 ^ k) ^ rationalRootExponent u v k := by
  simpa [pow_mul] using
    (rationalRootExponent_le_iff u v k (rationalRootExponent u v k) hu hv hk).mp le_rfl

theorem rationalRootExponent_before (u v k : ℕ)
    (hu : 0 < u) (hv : 0 < v) (hk : 0 < k)
    (j : ℕ) (hj : j < rationalRootExponent u v k) :
    v * (2 ^ k) ^ j < u := by
  by_contra hge
  have hle : u ≤ v * 2 ^ (k * j) := by simpa [pow_mul] using (not_lt.mp hge)
  exact (not_le_of_gt hj) ((rationalRootExponent_le_iff u v k j hu hv hk).mpr hle)

theorem rationalRootExponent_le_numerator (u v k : ℕ)
    (hu : 0 < u) (hv : 0 < v) (hk : 0 < k) :
    rationalRootExponent u v k ≤ u := by
  apply (rationalRootExponent_le_iff u v k u hu hv hk).mpr
  have hku : u ≤ k * u := by simpa using Nat.mul_le_mul_right u (show 1 ≤ k from hk)
  have hpow : 2 ^ u ≤ (2 : ℕ) ^ (k * u) :=
    pow_le_pow_right₀ (by norm_num) hku
  have hvpow : 2 ^ (k * u) ≤ v * 2 ^ (k * u) := by
    simpa using Nat.mul_le_mul_right (2 ^ (k * u)) (show 1 ≤ v from hv)
  exact (Nat.lt_two_pow_self (n := u)).le.trans (hpow.trans hvpow)

theorem rationalRootExponent_value (u v k : ℕ) :
    (2 : ℝ) ^ rationalRootExponent u v k = dyadicRootUp ((u : ℝ) / v) k := rfl

end SchurFormal.SelectorVM
