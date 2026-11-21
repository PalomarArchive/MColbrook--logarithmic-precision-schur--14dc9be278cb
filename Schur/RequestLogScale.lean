module
public import Schur.ControlGrowth
public section
namespace SchurFormal.ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem dyadicValue_log (k : ℕ) :
    Real.log (dyadicValue k) = -(k : ℝ) * Real.log 2 := by
  unfold dyadicValue
  rw [Real.log_zpow]
  simp only [Int.cast_neg,Int.cast_natCast]

theorem encoded_exponent_log_bound (x : ℝ) (k : ℕ)
    (hx : 0 < x) (hk : RequestEncoding x k) :
    (k : ℝ)*Real.log 2 < Real.log 2 - Real.log x := by
  have h := Real.log_lt_log (by positivity : 0 < x/2) hk.1
  rw [Real.log_div hx.ne' (by norm_num : (2 : ℝ) ≠ 0),dyadicValue_log] at h
  linarith

theorem log_request_lt_neg_log_two (x : ℝ) (hx : 0 < x) (hxhalf : x < 1/2) :
    Real.log x < -Real.log 2 := by
  have h := Real.log_lt_log hx hxhalf
  norm_num [Real.log_div] at h
  exact h

theorem logarithmicScale_lower (n : ℕ) (hn : 0 < n) (delta p : ℝ)
    (hd : 0 < delta) (hdhalf : delta < 1/2)
    (hp : 0 < p) (hphalf : p < 1/2) :
    2*Real.log 2 < logarithmicScale n delta p := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hln := Real.log_nonneg hn1
  have hld := log_request_lt_neg_log_two delta hd hdhalf
  have hlp := log_request_lt_neg_log_two p hp hphalf
  unfold logarithmicScale
  rw [Real.log_div (ne_of_gt (Nat.cast_pos.mpr hn)) (ne_of_gt (mul_pos hd hp)),
    Real.log_mul hd.ne' hp.ne']
  linarith

theorem inputScale_le_requested_log (n kd kp : ℕ) (hn : 0 < n)
    (delta p : ℝ) (hd : 0 < delta) (hdhalf : delta < 1/2)
    (hp : 0 < p) (hphalf : p < 1/2)
    (hkd : RequestEncoding delta kd) (hkp : RequestEncoding p kp) :
    (inputScale n kd kp : ℝ) ≤
      (3 / Real.log 2) * logarithmicScale n delta p := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hln := Real.log_nonneg hn1
  have hceil := Nat.ceil_lt_add_one (div_nonneg hln hl2.le)
  have hc := mul_lt_mul_of_pos_right hceil hl2
  have hid : (Real.log (n : ℝ) / Real.log 2 + 1) * Real.log 2 =
      Real.log (n : ℝ) + Real.log 2 := by field_simp
  rw [hid] at hc
  have hdk := encoded_exponent_log_bound delta kd hd hkd
  have hpk := encoded_exponent_log_bound p kp hp hkp
  have hL := logarithmicScale_lower n hn delta p hd hdhalf hp hphalf
  have hlogid : logarithmicScale n delta p =
      Real.log (n : ℝ) - Real.log delta - Real.log p := by
    unfold logarithmicScale
    rw [Real.log_div (ne_of_gt (Nat.cast_pos.mpr hn)) (ne_of_gt (mul_pos hd hp)),
      Real.log_mul hd.ne' hp.ne']
    ring
  have hraw : (inputScale n kd kp : ℝ) * Real.log 2 ≤
      logarithmicScale n delta p + 4*Real.log 2 := by
    rw [inputScale,Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    rw [hlogid]
    nlinarith
  have htop : (inputScale n kd kp : ℝ) * Real.log 2 ≤
      3 * logarithmicScale n delta p := by linarith
  calc
    _ ≤ (3 * logarithmicScale n delta p) / Real.log 2 :=
      (le_div_iff₀ hl2).mpr htop
    _ = _ := by ring

end SchurFormal.ControlGrowth
