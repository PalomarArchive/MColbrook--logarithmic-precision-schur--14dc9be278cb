module
public import Schur.NativeFinitePrefixBounds
public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

theorem transition_naturals_square {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (M : ℕ)
    (hM : ∀r,s.naturals r ≤ M) (h2 : 2 ≤ M) (hL : NativeLiteralBound P M) :
    ∀r,(transition P A tape s).naturals r ≤ M^2 := by
  have hMM : M ≤ M^2 := by nlinarith
  cases hs:s.status with
  | fault => simpa [transition,hs] using fun r=>(hM r).trans hMM
  | halted base => simpa [transition,hs] using fun r=>(hM r).trans hMM
  | running =>
    cases hprec:s.precision <;> cases hc:P.code s.pc
    all_goals intro r
    all_goals
      simp [transition,hs,hprec,hc,Function.update_apply]
    all_goals (try split_ifs)
    all_goals try simp only [Function.update_apply]
    all_goals (try split_ifs)
    all_goals
      first
      | exact (hM r).trans hMM
      | exact (hL s.pc _ _ _ hc).trans hMM
      | exact naturalOperation_le_square _ _ _ M (hM _) (hM _) h2

theorem runFrom_naturals_bound {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (B t : ℕ)
    (hB : 2 ≤ B) (hL : NativeLiteralBound P B)
    (hM : ∀r,s.naturals r ≤ B) :
    ∀r,(runFrom P A tape s t).naturals r ≤ B^(2^t) := by
  induction t with
  | zero => simpa only [runFrom,pow_zero,pow_one] using hM
  | succ t ih =>
    have hB1 : B ≤ B^(2^t) := by
      exact Nat.le_self_pow (by positivity : 2^t ≠ 0) B
    have h:=transition_naturals_square A tape (runFrom P A tape s t)
      (B^(2^t)) ih (hB.trans hB1) (by intro pc dst k next hc; exact (hL pc dst k next hc).trans hB1)
    have heq : (B^(2^t))^2 = B^(2^(t+1)) := by rw [←pow_mul,pow_succ]
    simpa only [runFrom,heq] using h

theorem runFrom_prefix_naturals_bound {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (B T : ℕ)
    (hB : 2 ≤ B) (hL : NativeLiteralBound P B)
    (hM : ∀r,s.naturals r ≤ B) :
    ∀t ≤ T,∀r,(runFrom P A tape s t).naturals r ≤ B^(2^T) := by
  intro t ht r
  exact (runFrom_naturals_bound A tape s B t hB hL hM r).trans
    (Nat.pow_le_pow_right (by omega : 0 < B)
      (Nat.pow_le_pow_right (by decide : 0 < 2) ht))

#print axioms transition_naturals_square
#print axioms runFrom_naturals_bound
#print axioms runFrom_prefix_naturals_bound
end SchurFormal.NativeControl.Compiler
