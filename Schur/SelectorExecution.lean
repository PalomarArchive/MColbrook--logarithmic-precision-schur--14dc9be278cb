module

public import Schur.SelectorProgram
public import Schur.SelectorComparisons

public section

namespace SchurFormal.SelectorVM

open SchurFormal.Operational

set_option autoImplicit false

theorem rationalRoot_program_returns {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (u v k : ℕ) (hu : 0 < u) (hv : 0 < v) (hk : 0 < k)
    (s : MachineState selectorProgram) (hpc : s.pc = 0) (hs : s.status = .running)
    (hnum : s.naturals 0 = u) (hden : s.naturals 3 = v)
    (hbase : s.naturals 4 = 2 ^ k) :
    let e := rationalRootExponent u v k
    let final := runFrom selectorProgram A tape s (4 * e + 5)
    final.status = .running ∧ final.pc = 9 ∧ final.naturals 5 = e := by
  dsimp only
  rw [selector_return_steps A tape u v (2 ^ k) (rationalRootExponent u v k) s
    hpc hs hnum hden hbase
    (rationalRootExponent_before u v k hu hv hk)
    (rationalRootExponent_terminal u v k hu hv hk)]
  exact ⟨selectorAfter_status _ _ _ _ s hs hnum hden hbase, rfl,
    selectorAfter_index _ _ _ _ s hs hnum hden hbase⟩

theorem rationalRoot_program_halts {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (u v k : ℕ) (hu : 0 < u) (hv : 0 < v) (hk : 0 < k)
    (s : MachineState selectorProgram) (hpc : s.pc = 0) (hs : s.status = .running)
    (hnum : s.naturals 0 = u) (hden : s.naturals 3 = v)
    (hbase : s.naturals 4 = 2 ^ k) :
    (runFrom selectorProgram A tape s (4 * rationalRootExponent u v k + 6)).status =
      .halted (rationalRootExponent u v k) :=
  selector_halts A tape u v (2 ^ k) (rationalRootExponent u v k) s
    hpc hs hnum hden hbase
    (rationalRootExponent_before u v k hu hv hk)
    (rationalRootExponent_terminal u v k hu hv hk)

theorem rationalRoot_program_prefix_active {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (u v k : ℕ) (hu : 0 < u) (hv : 0 < v) (hk : 0 < k)
    (s : MachineState selectorProgram) (hpc : s.pc = 0) (hs : s.status = .running)
    (hnum : s.naturals 0 = u) (hden : s.naturals 3 = v)
    (hbase : s.naturals 4 = 2 ^ k) :
    ∀ i < 4 * rationalRootExponent u v k + 5,
      (runFrom selectorProgram A tape s i).pc ≠ 9 :=
  selector_prefix_active A tape u v (2 ^ k) (rationalRootExponent u v k) s
    hpc hs hnum hden hbase
    (rationalRootExponent_before u v k hu hv hk)
    (rationalRootExponent_terminal u v k hu hv hk)

theorem rationalRoot_program_step_bound (u v k : ℕ) :
    ((4 * rationalRootExponent u v k + 6 : ℕ) : ℝ) ≤
      4 * max 0 (Real.logb 2 ((u : ℝ) / v) / k) + 10 := by
  let x : ℝ := Real.logb 2 ((u : ℝ) / v) / k
  by_cases hx : 0 ≤ x
  · have he := Nat.ceil_lt_add_one hx
    change (Nat.ceil x : ℝ) < x + 1 at he
    change ((4 * Nat.ceil x + 6 : ℕ) : ℝ) ≤ 4 * max 0 x + 10
    rw [max_eq_right hx]
    push_cast
    linarith
  · have he : Nat.ceil x = 0 := Nat.eq_zero_of_le_zero (Nat.ceil_le.mpr (by linarith))
    change ((4 * Nat.ceil x + 6 : ℕ) : ℝ) ≤ 4 * max 0 x + 10
    rw [he, max_eq_left (le_of_not_ge hx)]
    norm_num

end SchurFormal.SelectorVM
