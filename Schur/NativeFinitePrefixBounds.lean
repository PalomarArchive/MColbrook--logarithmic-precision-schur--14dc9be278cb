module
public import Schur.NativeExpressionCompilerCall
public import Mathlib.Tactic

public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

theorem naturalOperation_le_square (op : NaturalOperation) (x y M : ℕ)
    (hx : x ≤ M) (hy : y ≤ M) (h2 : 2 ≤ M) :
    naturalOperation op x y ≤ M^2 := by
  have hM : M ≤ M^2 := by nlinarith
  cases op
  · simp only [naturalOperation]
    nlinarith
  · exact (Nat.sub_le x y).trans (hx.trans hM)
  · simp only [naturalOperation]
    nlinarith
  · exact (Nat.div_le_self x y).trans (hx.trans hM)
  · exact (Nat.mod_le x y).trans (hx.trans hM)

@[expose] def NativeLiteralBound (P : Program) (L : ℕ) : Prop :=
  ∀ (pc : Fin (P.extraLabels+1)) (dst : Fin (P.extraNaturals+3))
    (k : ℕ) (next : Fin (P.extraLabels+1)),
    P.code pc = .natural dst k next → k ≤ L

theorem transition_native_naturals_square {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (M : ℕ)
    (hpure : ∀pc,NativeOnly (P.code pc))
    (hM : ∀r,s.naturals r ≤ M) (h2 : 2 ≤ M) (hL : NativeLiteralBound P M) :
    ∀r,(transition P A tape s).naturals r ≤ M^2 := by
  have hMM : M ≤ M^2 := by nlinarith
  cases hs:s.status with
  | fault => simpa [transition,hs] using fun r=>(hM r).trans hMM
  | halted base => simpa [transition,hs] using fun r=>(hM r).trans hMM
  | running =>
    have hcNative:=hpure s.pc
    cases hc:P.code s.pc <;> simp only [hc,NativeOnly] at hcNative
    all_goals try contradiction
    all_goals intro r
    all_goals
      simp [transition,hs,hc,Function.update_apply]
    all_goals (try split_ifs)
    all_goals try simp only [Function.update_apply]
    all_goals (try split_ifs)
    all_goals
      first
      | exact (hM r).trans hMM
      | exact (hL s.pc _ _ _ hc).trans hMM
      | exact naturalOperation_le_square _ _ _ M (hM _) (hM _) h2

theorem runFrom_native_naturals_bound {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (B t : ℕ)
    (hpure : ∀pc,NativeOnly (P.code pc))
    (hB : 2 ≤ B) (hL : NativeLiteralBound P B)
    (hM : ∀r,s.naturals r ≤ B) :
    ∀r,(runFrom P A tape s t).naturals r ≤ B^(2^t) := by
  induction t with
  | zero => simpa only [runFrom,pow_zero,pow_one] using hM
  | succ t ih =>
    have hB1 : B ≤ B^(2^t) := by
      exact Nat.le_self_pow (by positivity : 2^t ≠ 0) B
    have h:=transition_native_naturals_square A tape (runFrom P A tape s t)
      (B^(2^t)) hpure ih (hB.trans hB1) (by intro pc dst k next hc; exact (hL pc dst k next hc).trans hB1)
    have heq : (B^(2^t))^2 = B^(2^(t+1)) := by rw [←pow_mul,pow_succ]
    simpa only [runFrom,heq] using h

theorem runFrom_native_prefix_naturals_bound {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (B T : ℕ)
    (hpure : ∀pc,NativeOnly (P.code pc))
    (hB : 2 ≤ B) (hL : NativeLiteralBound P B)
    (hM : ∀r,s.naturals r ≤ B) :
    ∀t ≤ T,∀r,(runFrom P A tape s t).naturals r ≤ B^(2^T) := by
  intro t ht r
  exact (runFrom_native_naturals_bound A tape s B t hpure hB hL hM r).trans
    (Nat.pow_le_pow_right (by omega : 0 < B)
      (Nat.pow_le_pow_right (by decide : 0 < 2) ht))

#print axioms naturalOperation_le_square
#print axioms transition_native_naturals_square
#print axioms runFrom_native_naturals_bound
#print axioms runFrom_native_prefix_naturals_bound
end SchurFormal.NativeControl.Compiler
