module

public import Schur.ComputedProjector

/-! A bounded threshold scan chooses the nearest admissible rank.
The actual rounded subtraction and multiplication then implement its guard. -/

public section

namespace SchurFormal.TraceRank

set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def rankScan (v : ℝ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | fuel + 1, k => if v < (k : ℝ) + 1 / 2 then some k else rankScan v fuel (k + 1)

@[expose] noncomputable def rankSearch (m : ℕ) (v : ℝ) : Option ℕ :=
  if v < -(1 / 2 : ℝ) then none else rankScan v (m + 1) 0

theorem rankScan_some_bounds (v : ℝ) (fuel start r : ℕ)
    (h : rankScan v fuel start = some r) : start ≤ r ∧ r < start + fuel := by
  induction fuel generalizing start with
  | zero => simp [rankScan] at h
  | succ fuel ih =>
    simp only [rankScan] at h
    split_ifs at h with hv
    · have he : start = r := Option.some.inj h
      subst r
      constructor <;> omega
    · obtain ⟨hlo, hhi⟩ := ih (start + 1) h
      constructor <;> omega

theorem rankScan_correct (v : ℝ) (fuel start r : ℕ) (hstart : start ≤ r)
    (hfuel : r < start + fuel) (hclose : |v - (r : ℝ)| < 1 / 3) :
    rankScan v fuel start = some r := by
  induction fuel generalizing start with
  | zero => omega
  | succ fuel ih =>
    have hv := abs_lt.mp hclose
    by_cases hs : start = r
    · subst start
      rw [rankScan, ite_eq_left (by linarith)]
    · have hsr : start + 1 ≤ r := by omega
      have hsrR : (start : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hsr
      have hnot : ¬v < (start : ℝ) + 1 / 2 := by linarith
      rw [rankScan, ite_eq_right (fun ht => False.elim (hnot ht))]
      exact ih (start + 1) hsr (by omega)

theorem rankSearch_some_le (m r : ℕ) (v : ℝ) (h : rankSearch m v = some r) : r ≤ m := by
  unfold rankSearch at h
  split_ifs at h
  have ht := (rankScan_some_bounds v (m + 1) 0 r h).2
  omega

theorem rankSearch_correct (m r : ℕ) (v : ℝ) (hr : r ≤ m)
    (hclose : |v - (r : ℝ)| < 1 / 3) : rankSearch m v = some r := by
  have hv := abs_lt.mp hclose
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hnot : ¬v < -(1 / 2 : ℝ) := by linarith
  rw [rankSearch, ite_eq_right (fun ht => False.elim (hnot ht))]
  exact rankScan_correct v (m + 1) 0 r (Nat.zero_le _) (by omega) hclose

@[expose] noncomputable def roundedRankGuard (b : ℕ) (v : ℝ) (r : ℕ) : ℝ :=
  realValue (roundBits b (3 * |realValue (roundBits b (v - (r : ℝ)))|))

@[expose] noncomputable def traceRank (b m : ℕ) (v : ℝ) : Option ℕ :=
  (rankSearch m v).bind (fun r => if roundedRankGuard b v r ≤ 1 then some r else none)

theorem roundedRankGuard_le_one (b : ℕ) (hb : 2 ≤ b) (v : ℝ) (r : ℕ)
    (hclose : |v - (r : ℝ)| ≤ 1 / 8) : roundedRankGuard b v r ≤ 1 := by
  have hu0 := (roundingUnit_pos b).le
  have hu := roundingUnit_le_quarter b hb
  have hd := (roundBits_correct b hb (v - (r : ℝ))).2
  change |realValue (roundBits b (v - (r : ℝ))) - (v - (r : ℝ))| ≤
    roundingUnit b * |v - (r : ℝ)| at hd
  have htri := norm_add_le (realValue (roundBits b (v - (r : ℝ))) - (v - (r : ℝ))) (v - (r : ℝ))
  simp only [sub_add_cancel, Real.norm_eq_abs] at htri
  have hweighted := mul_le_mul_of_nonneg_left hclose hu0
  have hdelta : |realValue (roundBits b (v - (r : ℝ)))| ≤ 5 / 32 := by nlinarith
  have hg := (roundBits_correct b hb (3 * |realValue (roundBits b (v - (r : ℝ)))|)).2
  change |roundedRankGuard b v r - 3 * (|realValue (roundBits b (v - (r : ℝ)))|)| ≤
    roundingUnit b * |3 * (|realValue (roundBits b (v - (r : ℝ)))|)| at hg
  have hg' := (abs_le.mp hg).2
  have hpos : |3 * (|realValue (roundBits b (v - (r : ℝ)))|)| =
      3 * |realValue (roundBits b (v - (r : ℝ)))| := abs_of_nonneg (by positivity)
  rw [hpos] at hg'
  have hw := mul_le_mul_of_nonneg_left hdelta hu0
  nlinarith [abs_nonneg (realValue (roundBits b (v - (r : ℝ))))]

theorem traceRank_some_le (b m r : ℕ) (v : ℝ) (h : traceRank b m v = some r) : r ≤ m := by
  cases hs : rankSearch m v with
  | none => simp [traceRank, hs] at h
  | some k =>
    have hh : (if roundedRankGuard b v k ≤ 1 then some k else none) = some r := by
      simpa only [traceRank, hs, Option.bind_some] using h
    by_cases hg : roundedRankGuard b v k ≤ 1
    · rw [ite_eq_left hg] at hh
      have he : k = r := Option.some.inj hh
      subst r
      exact rankSearch_some_le m k v hs
    · simp [hg] at hh

theorem traceRank_correct (b : ℕ) (hb : 2 ≤ b) (m r : ℕ) (v : ℝ) (hr : r ≤ m)
    (hclose : |v - (r : ℝ)| ≤ 1 / 8) : traceRank b m v = some r := by
  have hs := rankSearch_correct m r v hr (lt_of_le_of_lt hclose (by norm_num))
  have hg := roundedRankGuard_le_one b hb v r hclose
  simp only [traceRank, hs, Option.bind_some, ite_eq_left hg]

end SchurFormal.TraceRank
