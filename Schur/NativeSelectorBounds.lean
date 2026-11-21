module
public import Schur.SelectorExecution
public import Mathlib.Tactic

public section
namespace SchurFormal.SelectorVM
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

theorem selector_initialize_nat_bound (s : MachineState selectorProgram) (M : ℕ)
    (hM : ∀ r, s.naturals r ≤ M) (h1 : 1 ≤ M) :
    ∀ r, (initializeState s).naturals r ≤ M := by
  intro r
  simp only [initializeState,Function.update_apply]
  split_ifs <;> first | exact hM _ | omega

theorem selector_iterate_nat_bound (v base i p k M : ℕ)
    (s : MachineState selectorProgram) (hM : ∀ r, s.naturals r ≤ M)
    (hindex : ∀ j ≤ k, i+j ≤ M)
    (hpower : ∀ j ≤ k, p*base^j ≤ M)
    (hprod : ∀ j ≤ k, v*(p*base^j) ≤ M) :
    ∀ r, (iterateAfter v base i p s k).naturals r ≤ M := by
  induction k generalizing i p s with
  | zero => exact hM
  | succ k ih =>
    have hi : i+1 ≤ M := hindex 1 (by omega)
    have hp : p*base ≤ M := by simpa using hpower 1 (by omega)
    have hvp : v*p ≤ M := by simpa using hprod 0 (by omega)
    apply ih (i+1) (p*base) (iterationState s v base i p)
    · intro r
      simp only [iterationState,Function.update_apply]
      split_ifs <;> first | exact hi | exact hp | exact hvp | exact hM _
    · intro j hj
      simpa only [Nat.add_assoc,Nat.add_comm 1 j] using hindex (j+1) (by omega)
    · intro j hj
      simpa only [pow_succ,Nat.mul_assoc,Nat.mul_comm base (base^j)]
        using hpower (j+1) (by omega)
    · intro j hj
      simpa only [pow_succ,Nat.mul_assoc,Nat.mul_comm base (base^j)]
        using hprod (j+1) (by omega)

theorem selector_loop_prefix_nat_bound {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState selectorProgram) (u v base e M t : ℕ)
    (h : SearchReady s u v base 0 1) (hM : ∀ r, s.naturals r ≤ M)
    (hbase : 1 ≤ base) (hi : e+1 ≤ M)
    (hp : base^e ≤ M) (hvp : v*base^e ≤ M)
    (hbefore : ∀ j<e, v*base^j < u) (ht : t ≤ 4*e+2) :
    ∀ r, (runFrom selectorProgram A tape s t).naturals r ≤ M := by
  let k := t/4
  let j := t%4
  have hj : j<4 := Nat.mod_lt t (by omega)
  have hdecomp : t = 4*k+j := by dsimp [k,j]; omega
  have hk : k≤e := by omega
  have hpj (l : ℕ) (hl : l≤e) : base^l ≤ M :=
    (Nat.pow_le_pow_right (by omega : 0<base) hl).trans hp
  have hvpj (l : ℕ) (hl : l≤e) : v*base^l ≤ M :=
    (Nat.mul_le_mul_left v (Nat.pow_le_pow_right (by omega : 0<base) hl)).trans hvp
  have hb := selector_iterate_nat_bound v base 0 1 k M s hM
    (by intro l hl; omega)
    (by intro l hl; simpa only [one_mul] using hpj l (by omega))
    (by intro l hl; simpa only [one_mul] using hvpj l (by omega))
  have hrun : runFrom selectorProgram A tape s t =
      runFrom selectorProgram A tape (iterateAfter v base 0 1 s k) j := by
    rw [hdecomp,runFrom_add,loop_steps A tape u v base 0 1 k s h]
    intro l hl
    simpa only [one_mul] using hbefore l (by omega)
  rw [hrun]
  have hr := iterateAfter_ready u v base 0 1 k s h
  have hidx : (iterateAfter v base 0 1 s k).naturals 5 = k := by simpa using hr.index
  have hpw : (iterateAfter v base 0 1 s k).naturals 6 = base^k := by simpa using hr.power
  rcases show j=0 ∨ j=1 ∨ j=2 ∨ j=3 by omega with h0 | h1 | h2 | h3
  · simpa only [h0,runFrom] using hb
  · intro r
    simp [h1,runFrom,transition,selectorProgram,hr.pc,hr.status,hr.denominator,
      hpw,naturalOperation,Function.update_apply]
    split_ifs <;> first | exact hvpj k hk | exact hb r
  · intro r
    simp [h2,runFrom,transition,selectorProgram,hr.pc,hr.status,hr.denominator,
      hpw,hr.numerator,naturalOperation,Function.update_apply]
    split_ifs <;> first | exact hvpj k hk | exact hb r
  · have hklt : k<e := by omega
    have hlt : v*base^k < u := hbefore k hklt
    intro r
    simp [h3,runFrom,transition,selectorProgram,hr.pc,hr.status,hr.denominator,
      hpw,hr.numerator,hidx,hr.one,hlt,naturalOperation,Function.update_apply]
    split_ifs <;> first | exact hvpj k hk | exact hb r | omega

theorem selector_entry_prefix_nat_bound {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState selectorProgram) (u v base e M t : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running)
    (hu : s.naturals 0=u) (hv : s.naturals 3=v) (hb : s.naturals 4=base)
    (hM : ∀ r, s.naturals r ≤ M) (hbase : 1≤base)
    (hi : e+1≤M) (hp : base^e≤M) (hvp : v*base^e≤M)
    (hbefore : ∀ j<e,v*base^j<u) (ht : t≤4*e+5) :
    ∀ r, (runFrom selectorProgram A tape s t).naturals r≤M := by
  by_cases hsmall : t<3
  · interval_cases t <;> intro r
    all_goals simp [runFrom,transition,selectorProgram,hpc,hs,Function.update_apply]
    all_goals first | exact hM _ | (split_ifs <;> first | exact hM _ | omega)
  · have ht3 : 3≤t := by omega
    have hrun : runFrom selectorProgram A tape s t =
        runFrom selectorProgram A tape (initializeState s) (t-3) := by
      nth_rw 1 [show t=3+(t-3) by omega]
      rw [runFrom_add,initialize_steps A tape s hpc hs]
    rw [hrun]
    exact selector_loop_prefix_nat_bound A tape (initializeState s) u v base e M (t-3)
      (initialize_ready s u v base hs hu hv hb)
      (selector_initialize_nat_bound s M hM (by omega)) hbase hi hp hvp hbefore (by omega)

#print axioms selector_initialize_nat_bound
#print axioms selector_iterate_nat_bound
#print axioms selector_loop_prefix_nat_bound
#print axioms selector_entry_prefix_nat_bound
end SchurFormal.SelectorVM
