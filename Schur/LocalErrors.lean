module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Propagation of local errors through uniformly Lipschitz iterates

This proves the distance induction in Lemma 3.3 in an arbitrary metric space. The
uniform neighbourhood estimate is a hypothesis of that lemma. Establishing
it for the matrix Newton map is a separate analytic obligation.
-/

public section

namespace SchurFormal

theorem dist_le_sum_adjacent {E : Type*} [PseudoMetricSpace E]
    (z : ℕ → E) (j : ℕ) :
    dist (z j) (z 0) ≤ ∑ k ∈ Finset.range j, dist (z (k + 1)) (z k) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ ≤ dist (z (j + 1)) (z j) + dist (z j) (z 0) := dist_triangle _ _ _
      _ ≤ dist (z (j + 1)) (z j) + ∑ k ∈ Finset.range j,
          dist (z (k + 1)) (z k) := add_le_add le_rfl ih
      _ = _ := by rw [Finset.sum_range_succ]; ring

/-- Follow each local error through all remaining exact iterations once. -/
theorem propagatedLocalErrors_le {E : Type*} [PseudoMetricSpace E]
    (f : E → E) (x : E) (Y : ℕ → E) (j : ℕ) (L e ρ : ℝ)
    (he : 0 ≤ e)
    (h0 : dist (Y 0) x ≤ e) (h0ball : dist (Y 0) x ≤ ρ)
    (hball : ∀ k, k < j →
      dist (Y (k + 1)) ((f^[k + 1]) x) ≤ ρ ∧
      dist (f (Y k)) ((f^[k + 1]) x) ≤ ρ)
    (hstep : ∀ k, k < j → dist (Y (k + 1)) (f (Y k)) ≤ e)
    (hU : ∀ k r a b, dist a ((f^[k]) x) ≤ ρ →
      dist b ((f^[k]) x) ≤ ρ → dist ((f^[r]) a) ((f^[r]) b) ≤ L * dist a b)
    (hL : 0 ≤ L) :
    dist (Y j) ((f^[j]) x) ≤ ((j : ℝ) + 1) * L * e := by
  let z : ℕ → E := fun k => (f^[j - k]) (Y k)
  have hchain := dist_le_sum_adjacent z j
  have hterms : ∀ k ∈ Finset.range j, dist (z (k + 1)) (z k) ≤ L * e := by
    intro k hk
    have hkj : k < j := Finset.mem_range.mp hk
    have hindices : j - k = (j - (k + 1)) + 1 := by omega
    have hcompose : (f^[j - k]) (Y k) = (f^[j - (k + 1)]) (f (Y k)) := by
      rw [hindices, Function.iterate_succ_apply]
    have hbound := hU (k + 1) (j - (k + 1)) (Y (k + 1)) (f (Y k))
      (hball k hkj).1 (hball k hkj).2
    change dist ((f^[j - (k + 1)]) (Y (k + 1))) ((f^[j - k]) (Y k)) ≤ _
    rw [hcompose]
    exact hbound.trans (mul_le_mul_of_nonneg_left (hstep k hkj) hL)
  have hsum : (∑ k ∈ Finset.range j, dist (z (k + 1)) (z k)) ≤ (j : ℝ) * (L * e) := by
    calc
      _ ≤ ∑ _k ∈ Finset.range j, L * e := Finset.sum_le_sum hterms
      _ = _ := by simp
  have hinit : dist ((f^[j]) (Y 0)) ((f^[j]) x) ≤ L * e := by
    have h := hU 0 j (Y 0) x (by simpa using h0ball) (by simp; linarith [(dist_nonneg : 0 ≤ dist (Y 0) x)])
    exact h.trans (mul_le_mul_of_nonneg_left h0 hL)
  have hchain' : dist (Y j) ((f^[j]) (Y 0)) ≤ (j : ℝ) * (L * e) := by
    simpa [z] using hchain.trans hsum
  calc
    _ ≤ dist (Y j) ((f^[j]) (Y 0)) + dist ((f^[j]) (Y 0)) ((f^[j]) x) :=
      dist_triangle _ _ _
    _ ≤ (j : ℝ) * (L * e) + L * e := add_le_add hchain' hinit
    _ = _ := by ring

/-- The smallness condition makes every neighbourhood hypothesis in the
propagation lemma available inductively, without a factor L per step. -/
theorem localErrorInduction {E : Type*} [PseudoMetricSpace E]
    (f : E → E) (x : E) (Y : ℕ → E) (N : ℕ) (L e ρ : ℝ)
    (hL : 1 ≤ L) (he : 0 ≤ e) (hρ : 0 < ρ)
    (hsmall : e ≤ ρ / (4 * ((N : ℝ) + 1) * L ^ 2))
    (h0 : dist (Y 0) x ≤ e)
    (hstep : ∀ k, k < N → dist (Y (k + 1)) (f (Y k)) ≤ e)
    (hU : ∀ k r a b, dist a ((f^[k]) x) ≤ ρ →
      dist b ((f^[k]) x) ≤ ρ → dist ((f^[r]) a) ((f^[r]) b) ≤ L * dist a b) :
    ∀ j, j ≤ N → dist (Y j) ((f^[j]) x) ≤ ((j : ℝ) + 1) * L * e := by
  have hL0 : 0 < L := by linarith
  have hN0 : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hden : 0 < 4 * ((N : ℝ) + 1) * L ^ 2 := by positivity
  have hbudget : 4 * ((N : ℝ) + 1) * L ^ 2 * e ≤ ρ := by
    have h := (le_div_iff₀ hden).mp hsmall
    nlinarith [h]
  have hLsq : 1 ≤ L ^ 2 := by nlinarith [sq_nonneg (L - 1)]
  have heρ : e ≤ ρ / 4 := by
    have hextra : e ≤ ((N : ℝ) + 1) * L ^ 2 * e := by
      have hproduct : 1 ≤ ((N : ℝ) + 1) * L ^ 2 := by nlinarith
      simpa using mul_le_mul_of_nonneg_right hproduct he
    nlinarith [hextra, hbudget]
  have h0ball : dist (Y 0) x ≤ ρ := by linarith
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero =>
      simpa using h0.trans (show e ≤ L * e by nlinarith)
    | succ s =>
      have hball : ∀ k, k < s + 1 →
          dist (Y (k + 1)) ((f^[k + 1]) x) ≤ ρ ∧
          dist (f (Y k)) ((f^[k + 1]) x) ≤ ρ := by
        intro k hk
        have hkN : k < N := by omega
        have hkbound := ih k hk (by omega : k ≤ N)
        have hcast : (k : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast (Nat.succ_le_succ (Nat.le_of_lt hkN))
        have hcoarse : dist (Y k) ((f^[k]) x) ≤ ((N : ℝ) + 1) * L * e :=
          hkbound.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hcast hL0.le) he)
        have hnextbound : L * dist (Y k) ((f^[k]) x) ≤ ρ / 4 := by
          have hmul := mul_le_mul_of_nonneg_left hcoarse hL0.le
          nlinarith [hmul, hbudget]
        have hkball : dist (Y k) ((f^[k]) x) ≤ ρ := by
          have h := mul_le_mul_of_nonneg_right hL ((dist_nonneg : 0 ≤ dist (Y k) ((f^[k]) x)))
          nlinarith [h, hnextbound]
        have hf : dist (f (Y k)) ((f^[k + 1]) x) ≤ ρ / 4 := by
          have h := hU k 1 (Y k) ((f^[k]) x) hkball (by simp; linarith)
          have h' : dist (f (Y k)) ((f^[k + 1]) x) ≤ L * dist (Y k) ((f^[k]) x) := by
            simpa only [Function.iterate_one, Function.iterate_succ_apply', Function.iterate_zero, id_eq] using h
          exact h'.trans hnextbound
        have hy : dist (Y (k + 1)) ((f^[k + 1]) x) ≤ ρ := by
          have htri := dist_triangle (Y (k + 1)) (f (Y k)) ((f^[k + 1]) x)
          have hlocal := hstep k hkN
          linarith
        exact ⟨hy, by linarith⟩
      exact propagatedLocalErrors_le f x Y (s + 1) L e ρ he h0 h0ball hball
        (fun k hk => hstep k (by omega)) hU hL0.le

end SchurFormal
