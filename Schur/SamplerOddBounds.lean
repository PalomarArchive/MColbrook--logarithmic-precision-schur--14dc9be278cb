module
public import Schur.SamplerOddLoop
public import Schur.MachineNaturalBounds
public import Schur.NativeReturnBounds
public section
namespace SchurFormal.SamplerOddVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem odd_literal_bound (M : ℕ) (hM : 2≤M) : NativeLiteralBound oddProgram M := by
  intro pc dst k next hc
  fin_cases pc <;> simp only [oddProgram] at hc <;> cases hc <;> omega

theorem odd_initialize_naturals (s : MachineState oddProgram) (b M : ℕ)
    (hM : 2≤M) (h : ∀r,s.naturals r≤M) :
    ∀r,(oddInitialize s b).naturals r≤M := by
  intro r
  simp only [oddInitialize,Function.update_apply]
  split_ifs <;> first | omega | exact h r

theorem odd_iteration_naturals (s : MachineState oddProgram) (b mode j J M : ℕ)
    (h : ∀r,s.naturals r≤M) (hj : j<J) (hmode : mode≤1) (hbudget : 2*J+2≤M) :
    ∀r,(oddIteration s b mode j).naturals r≤M := by
  have hmod:j%2≤1:=by omega
  have hprod:(j%2)*mode≤1:=(Nat.mul_le_mul hmod hmode).trans (by decide)
  intro r
  simp only [oddIteration,Function.update_apply]
  split_ifs <;> first | omega | exact h r

theorem odd_after_naturals (s : MachineState oddProgram) (b mode j k J M : ℕ)
    (h : ∀r,s.naturals r≤M) (hbound : j+k≤J)
    (hmode : mode≤1) (hbudget : 2*J+2≤M) :
    ∀r,(oddAfter b mode j s k).naturals r≤M := by
  revert hbound
  induction k with
  | zero=>intro _;exact h
  | succ k ih=>
    intro hbound
    exact odd_iteration_naturals (oddAfter b mode j s k) b mode (j+k) J M
      (ih (by omega)) (by omega) hmode hbudget

theorem odd_loop_prefix_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState oddProgram) (b J mode j k M : ℕ)
    (hb : 2≤b) (hReady : OddReady s b J mode j)
    (hNat : ∀r,s.naturals r≤M) (hM : 2≤M) (hbound : j+k≤J)
    (hmode : mode≤1) (hbudget : 2*J+2≤M) :
    ∀t,t≤11*k → ∀r,(runFrom oddProgram A tape s t).naturals r≤M^(2^11) := by
  intro t ht r
  let q:=t/11
  let rem:=t%11
  have hq:q≤k:=by dsimp [q];omega
  have hrem:rem≤11:=by dsimp [rem];omega
  have hEq:t=11*q+rem:=by dsimp [q,rem];omega
  have hBoundary:=odd_after_naturals s b mode j q J M hNat (by omega) hmode hbudget
  have hRun:=odd_loop_steps A tape s b hb J mode j q hReady (by omega)
  rw [hEq,runFrom_add,hRun]
  exact runFrom_prefix_naturals_bound A tape (oddAfter b mode j s q) M 11 hM
    (odd_literal_bound M hM) hBoundary rem hrem r

theorem odd_entry_prefix_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState oddProgram) (b J mode M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hb : 2≤b) (hJ : s.naturals 4=J) (hmodeReg : s.naturals 9=mode)
    (hmode : mode≤1) (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hbudget : 2*J+2≤M) :
    ∀t,t≤11*J+6 → ∀r,(runFrom oddProgram A tape s t).naturals r≤M^(2^11) := by
  intro t ht r
  by_cases hshort:t≤5
  · exact (runFrom_prefix_naturals_bound A tape s M 5 hM
      (odd_literal_bound M hM) hNat t hshort r).trans
        (Nat.pow_le_pow_right (by omega) (by decide))
  have hInit:=odd_initialize_steps A tape s b hpc hs hp
  have hInitNat:=odd_initialize_naturals s b M hM hNat
  have hReady:=odd_initialize_ready s b J mode hs hp hJ hmodeReg
  by_cases hloop:t≤5+11*J
  · have hRec:=odd_loop_prefix_naturals A tape (oddInitialize s b) b J mode 0 J M
      hb hReady hInitNat hM (by omega) hmode hbudget (t-5) (by omega) r
    have heq:t=5+(t-5):=by omega
    rw [heq,runFrom_add,hInit]
    exact hRec
  · have heq:t=11*J+6:=by omega
    rw [heq,odd_return_from_entry A tape s b hb J mode hpc hs hp hJ hmodeReg]
    exact (odd_after_naturals (oddInitialize s b) b mode 0 J J M hInitNat
      (by omega) hmode hbudget r).trans (Nat.le_self_pow (by decide) M)

theorem odd_entry_all_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState oddProgram) (b J mode M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hb : 2≤b) (hJ : s.naturals 4=J) (hmodeReg : s.naturals 9=mode)
    (hmode : mode≤1) (hM : 2≤M) (hNat : ∀r,s.naturals r≤M)
    (hbudget : 2*J+2≤M) :
    ∀t,∀r,(runFrom oddProgram A tape s t).naturals r≤M^(2^11) := by
  apply runFrom_bound_of_active_return A tape s (11*J+6) _ 17 0 rfl
    (odd_entry_active A tape s b hb J mode hpc hs hp hJ hmodeReg).1
  exact odd_entry_prefix_naturals A tape s b J mode M hpc hs hp hb hJ hmodeReg
    hmode hM hNat hbudget

end SchurFormal.SamplerOddVM
