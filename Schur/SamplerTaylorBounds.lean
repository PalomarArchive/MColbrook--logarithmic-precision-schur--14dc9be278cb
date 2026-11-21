module
public import Schur.SamplerTaylorLoop
public import Schur.MachineNaturalBounds
public import Schur.NativeReturnBounds
public section
namespace SchurFormal.SamplerTaylorVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem taylor_literal_bound (M : ℕ) (hM : 2≤M) :
    NativeLiteralBound taylorProgram M := by
  intro pc dst k next hc
  fin_cases pc <;> simp only [taylorProgram] at hc <;> cases hc <;> omega

theorem taylor_initialize_naturals (s : MachineState taylorProgram) (b M : ℕ)
    (hM : 2≤M) (h : ∀r,s.naturals r≤M) :
    ∀r,(taylorInitialize s b).naturals r≤M := by
  intro r
  simp only [taylorInitialize,Function.update_apply]
  split_ifs <;> first | omega | exact h r

theorem taylor_iteration_naturals (s : MachineState taylorProgram)
    (b offset j J M : ℕ) (h : ∀r,s.naturals r≤M^2)
    (hj : j<J) (hoffset : offset≤1) (hbudget : 2*J+4≤M) :
    ∀r,(taylorIteration s b offset j).naturals r≤M^2 := by
  have ha:2*j+offset+1≤M:=by omega
  have ha1:2*j+offset+1+1≤M:=by omega
  have hprod:(2*j+offset+1)*(2*j+offset+1+1)≤M^2:=by
    simpa only [pow_two] using Nat.mul_le_mul ha ha1
  have hM2:M≤M^2:=Nat.le_self_pow (by decide) M
  intro r
  simp only [taylorIteration,Function.update_apply]
  split_ifs <;> first | omega | exact h r

theorem taylor_after_naturals (s : MachineState taylorProgram)
    (b offset j k J M : ℕ) (h : ∀r,s.naturals r≤M^2)
    (hbound : j+k≤J) (hoffset : offset≤1) (hbudget : 2*J+4≤M) :
    ∀r,(taylorAfter b offset j s k).naturals r≤M^2 := by
  revert hbound
  induction k with
  | zero=>intro _;exact h
  | succ k ih=>
    intro hbound
    exact taylor_iteration_naturals (taylorAfter b offset j s k) b offset
      (j+k) J M (ih (by omega)) (by omega) hoffset hbudget

theorem taylor_loop_prefix_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState taylorProgram) (b J offset j k M : ℕ)
    (hb : 2≤b) (hReady : TaylorReady s b J offset j)
    (hNat : ∀r,s.naturals r≤M^2) (hM : 2≤M) (hbound : j+k≤J)
    (hoffset : offset≤1) (hbudget : 2*J+4≤M) :
    ∀t,t≤12*k → ∀r,(runFrom taylorProgram A tape s t).naturals r≤(M^2)^(2^12) := by
  intro t ht r
  let q:=t/12
  let rem:=t%12
  have hq:q≤k:=by dsimp [q];omega
  have hrem:rem≤12:=by dsimp [rem];omega
  have hEq:t=12*q+rem:=by dsimp [q,rem];omega
  have hBoundary:=taylor_after_naturals s b offset j q J M hNat
    (by omega) hoffset hbudget
  have hRun:=taylor_loop_steps A tape s b hb J offset j q hReady (by omega)
  have hM2:2≤M^2:=hM.trans (Nat.le_self_pow (by decide) M)
  rw [hEq,runFrom_add,hRun]
  exact runFrom_prefix_naturals_bound A tape (taylorAfter b offset j s q) (M^2) 12 hM2
    (taylor_literal_bound (M^2) hM2) hBoundary rem hrem r

theorem taylor_entry_prefix_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState taylorProgram) (b J offset M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hb : 2≤b) (hJ : s.naturals 4=J) (hoffsetReg : s.naturals 7=offset)
    (hoffset : offset≤1) (hM : 2≤M) (hNat : ∀r,s.naturals r≤M^2)
    (hbudget : 2*J+4≤M) :
    ∀t,t≤12*J+6 → ∀r,(runFrom taylorProgram A tape s t).naturals r≤(M^2)^(2^12) := by
  intro t ht r
  have hM2:2≤M^2:=hM.trans (Nat.le_self_pow (by decide) M)
  by_cases hshort:t≤5
  · exact (runFrom_prefix_naturals_bound A tape s (M^2) 5 hM2
      (taylor_literal_bound (M^2) hM2) hNat t hshort r).trans
        (Nat.pow_le_pow_right (by omega) (by decide))
  have hInit:=taylor_initialize_steps A tape s b hpc hs hp
  have hInitNat:=taylor_initialize_naturals s b (M^2) hM2 hNat
  have hReady:=taylor_initialize_ready s b J offset hs hp hJ hoffsetReg
  by_cases hloop:t≤5+12*J
  · have hRec:=taylor_loop_prefix_naturals A tape (taylorInitialize s b) b J offset 0 J M
      hb hReady hInitNat hM (by omega) hoffset hbudget (t-5) (by omega) r
    have heq:t=5+(t-5):=by omega
    rw [heq,runFrom_add,hInit]
    exact hRec
  · have heq:t=12*J+6:=by omega
    rw [heq,taylor_return_from_entry A tape s b hb J offset hpc hs hp hJ hoffsetReg]
    exact (taylor_after_naturals (taylorInitialize s b) b offset 0 J J M hInitNat
      (by omega) hoffset hbudget r).trans (Nat.le_self_pow (by decide) (M^2))

theorem taylor_entry_all_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState taylorProgram) (b J offset M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hb : 2≤b) (hJ : s.naturals 4=J) (hoffsetReg : s.naturals 7=offset)
    (hoffset : offset≤1) (hM : 2≤M) (hNat : ∀r,s.naturals r≤M^2)
    (hbudget : 2*J+4≤M) :
    ∀t,∀r,(runFrom taylorProgram A tape s t).naturals r≤(M^2)^(2^12) := by
  apply runFrom_bound_of_active_return A tape s (12*J+6) _ 17 0 rfl
    (taylor_entry_active A tape s b hb J offset hpc hs hp hJ hoffsetReg).1
  exact taylor_entry_prefix_naturals A tape s b J offset M hpc hs hp hb hJ hoffsetReg
    hoffset hM hNat hbudget

end SchurFormal.SamplerTaylorVM
