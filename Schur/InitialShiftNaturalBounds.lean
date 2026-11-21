module
public import Schur.InitialShiftValue
public import Schur.MachineNaturalBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.InitialShiftVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

theorem shift_literal_bound (M : ℕ) (hM : 2 ≤ M) : NativeLiteralBound shiftProgram M := by
  intro pc dst k next hc
  fin_cases pc <;> simp only [shiftProgram] at hc <;> cases hc <;> omega

theorem initialized_naturals (s : MachineState shiftProgram) (b M : ℕ)
    (hM : 2 ≤ M) (hNat : ∀r,s.naturals r ≤ M) :
    ∀r,(initialized s b).naturals r ≤ M := by
  intro r
  simp only [initialized,Function.update_apply]
  split_ifs <;> first | exact hNat _ | omega

theorem entryAfter_naturals (s : MachineState shiftProgram) (b m : ℕ) (horizontal : Bool)
    (src out i j M : ℕ) (hi : i < m) (hj : j < m) (hm : m ≤ M)
    (hNat : ∀r,s.naturals r ≤ M) (hEnd : out+2*m*m ≤ M) :
    ∀r,(entryAfter s b m horizontal src out i j).naturals r ≤ M := by
  have hflat : m*i+j < m*m := rowMajor_lt_square (⟨i,hi⟩ : Fin m) ⟨j,hj⟩
  have hOffset : 2*(i*m+j) ≤ M := by nlinarith
  have hAddress : out+2*(i*m+j)+1 ≤ M := by nlinarith
  intro r
  simp only [entryAfter,Function.update_apply]
  split_ifs <;> first | exact hNat _ | omega

theorem rowAdvance_naturals (s : MachineState shiftProgram) (m M : ℕ)
    (hNat : ∀r,s.naturals r ≤ M) (hm : m ≤ M) (hrow : s.naturals 10 < m) :
    ∀r,(rowAdvance s).naturals r ≤ M := by
  intro r
  simp only [rowAdvance,Function.update_apply]
  split_ifs <;> first | exact hNat _ | omega

theorem shift_small_prefix {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState shiftProgram) (M T : ℕ) (hM : 2 ≤ M) (hNat : ∀r,s.naturals r ≤ M)
    (hT : T ≤ 20) :
    ∀t,t ≤ T → ∀r,(runFrom shiftProgram A tape s t).naturals r ≤ M^(2^20) := by
  intro t ht r
  exact (runFrom_prefix_naturals_bound A tape s M T hM (shift_literal_bound M hM) hNat t ht r).trans
    (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by decide) hT))

theorem columns_natural_bounds {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (tape : Fin cap→Bool) (b m : ℕ) (horizontal : Bool) (src out i j fuel M : ℕ)
    (s : MachineState shiftProgram) (h : ShiftReady s b m horizontal src out i j)
    (hi : i < m) (hfit : j+fuel ≤ m) (hM : 2 ≤ M)
    (hNat : ∀r,s.naturals r ≤ M) (hEnd : out+2*m*m ≤ M) :
    (∀r,(columnsAfter b m horizontal src out j fuel s).naturals r ≤ M) ∧
      (∀t,t ≤ 19*fuel → ∀r,(runFrom shiftProgram A tape s t).naturals r ≤ M^(2^20)) := by
  induction fuel generalizing s j with
  | zero =>
    refine ⟨hNat,?_⟩
    intro t ht r
    have ht0 : t=0 := by omega
    rw [ht0]
    exact (hNat r).trans (Nat.le_self_pow (by decide) M)
  | succ fuel ih =>
    have hj : j < m := by omega
    have hm : m ≤ M := by rw [←h.order];exact hNat 3
    have hNextNat := entryAfter_naturals s b m horizontal src out i j M hi hj hm hNat hEnd
    have hNextReady := entryAfter_ready s b m horizontal src out i j h
    have htail := ih (j+1) (entryAfter s b m horizontal src out i j) hNextReady (by omega) hNextNat
    constructor
    · simpa only [columnsAfter,h.row] using htail.1
    · have hStep := entry_steps A tape s b m horizontal src out i j h hj
      have hAll := prefix_naturals_append A tape s (entryAfter s b m horizontal src out i j)
        19 (19*fuel) (M^(2^20)) hStep
        (shift_small_prefix A tape s M 19 hM hNat (by decide)) htail.2
      simpa only [show 19*(fuel+1)=19+19*fuel by omega] using hAll

#print axioms shift_literal_bound
#print axioms initialized_naturals
#print axioms entryAfter_naturals
#print axioms rowAdvance_naturals
#print axioms shift_small_prefix
#print axioms columns_natural_bounds
end SchurFormal.InitialShiftVM
