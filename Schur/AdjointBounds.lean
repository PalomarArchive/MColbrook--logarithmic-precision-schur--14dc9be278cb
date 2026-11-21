module
public import Schur.AdjointProgram
public import Schur.AdjointIndices
public import Schur.MachineNaturalBounds
public import Schur.NativeReturnBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.AdjointVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem adjoint_literal_bound (M : ℕ) (hM:2≤M) : NativeLiteralBound adjointProgram M:=by
  intro pc dst k next hc
  fin_cases pc <;> simp only [adjointProgram] at hc <;> cases hc <;> omega

theorem initialized_naturals (s : MachineState adjointProgram) (b m M : ℕ)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hcount:m*m≤M) :
    ∀r,(initialized s b m).naturals r≤M := by
  intro r
  simp only [initialized,Function.update_apply]
  split_ifs <;> first | omega | exact hNat r

theorem entry_naturals (s : MachineState adjointProgram) (b m source target k M : ℕ)
    (hNat:∀r,s.naturals r≤M) (hk:k<m*m)
    (hsource:source+2*(m*m)+1≤M) (htarget:target+2*(m*m)+1≤M) :
    ∀r,(entryAfter s b m source target k).naturals r≤M := by
  have ht:=transposeIndex_lt hk
  have hd:k/m≤k:=Nat.div_le_self k m
  have hr:k%m≤k:=Nat.mod_le k m
  intro r
  simp only [entryAfter,sourceAddress,targetAddress,Function.update_apply]
  change m*(k%m)+k/m<m*m at ht
  split_ifs <;> first | omega | exact hNat r

theorem loop_naturals (s : MachineState adjointProgram) (b m source target k l M : ℕ)
    (hNat:∀r,s.naturals r≤M) (hk:k+l≤m*m)
    (hsource:source+2*(m*m)+1≤M) (htarget:target+2*(m*m)+1≤M) :
    ∀r,(loopAfter b m source target s k l).naturals r≤M := by
  induction l generalizing s k with
  | zero=>exact hNat
  | succ l ih=>
    exact ih _ (k+1) (entry_naturals s b m source target k M hNat (by omega) hsource htarget)
      (by omega)

theorem loop_prefix_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState adjointProgram) (b m source target k l M : ℕ)
    (h:Ready s b m source target k) (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hk:k+l≤m*m) (hsource:source+2*(m*m)+1≤M) (htarget:target+2*(m*m)+1≤M) :
    ∀t,t≤17*l → ∀r,(runFrom adjointProgram A tape s t).naturals r≤M^(2^17) := by
  intro t ht r
  let q:=t/17
  let rem:=t%17
  have hq:q≤l:=by dsimp [q];omega
  have hrem:rem≤17:=by dsimp [rem];omega
  have hEq:t=17*q+rem:=by dsimp [q,rem];omega
  have hb:=loop_naturals s b m source target k q M hNat (by omega) hsource htarget
  have hr:=loop_steps A tape s b m source target k q h (by omega)
  rw [hEq,runFrom_add,hr]
  exact runFrom_prefix_naturals_bound A tape _ M 17 hM
    (adjoint_literal_bound M hM) hb rem hrem r

theorem adjoint_entry_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState adjointProgram) (b m source target M : ℕ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 3=m) (hsrc:s.naturals 4=source) (hout:s.naturals 5=target)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hsource:source+2*(m*m)+1≤M) (htarget:target+2*(m*m)+1≤M) :
    (∀r,(runFrom adjointProgram A tape s (17*(m*m)+6)).naturals r≤M) ∧
    ∀t,t≤17*(m*m)+6 → ∀r,(runFrom adjointProgram A tape s t).naturals r≤M^(2^17) := by
  let pre:=initialized s b m
  let mid:=loopAfter b m source target pre 0 (m*m)
  have hInit:=initialize_steps A tape s b m hpc hs hp hm
  have hPre:=initialized_naturals s b m M hM hNat (by omega)
  have hReady:=initialized_ready s b m source target hs hp hm hsrc hout
  have hRun:=loop_steps A tape pre b m source target 0 (m*m) hReady (by omega)
  have hMid:=loop_naturals pre b m source target 0 (m*m) M hPre (by omega) hsource htarget
  constructor
  · rw [adjoint_entry_return A tape s b m source target hpc hs hp hm hsrc hout]
    exact hMid
  · have hFirst:∀t,t≤5 → ∀r,(runFrom adjointProgram A tape s t).naturals r≤M^(2^17):=by
      intro t ht r
      exact (runFrom_prefix_naturals_bound A tape s M 5 hM (adjoint_literal_bound M hM)
        hNat t ht r).trans (Nat.pow_le_pow_right (by omega) (by decide))
    have hLoop:=loop_prefix_naturals A tape pre b m source target 0 (m*m) M hReady
      hM hPre (by omega) hsource htarget
    have hLast:∀t,t≤1 → ∀r,(runFrom adjointProgram A tape mid t).naturals r≤M^(2^17):=by
      intro t ht r
      exact (runFrom_prefix_naturals_bound A tape mid M 1 hM (adjoint_literal_bound M hM)
        hMid t ht r).trans (Nat.pow_le_pow_right (by omega) (by decide))
    have hRest:=prefix_naturals_append A tape pre mid (17*(m*m)) 1 (M^(2^17))
      hRun hLoop hLast
    have hAll:=prefix_naturals_append A tape s pre 5 (17*(m*m)+1) (M^(2^17))
      hInit hFirst hRest
    simpa only [show 5+(17*(m*m)+1)=17*(m*m)+6 by omega] using hAll

theorem adjoint_all_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState adjointProgram) (b m source target M : ℕ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hm:s.naturals 3=m) (hsrc:s.naturals 4=source) (hout:s.naturals 5=target)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hsource:source+2*(m*m)+1≤M) (htarget:target+2*(m*m)+1≤M) :
    ∀t,∀r,(runFrom adjointProgram A tape s t).naturals r≤M^(2^17) := by
  have h:=adjoint_entry_natural_bounds A tape s b m source target M
    hpc hs hp hm hsrc hout hM hNat hsource htarget
  have hr:=adjoint_entry_active A tape s b m source target hpc hs hp hm hsrc hout
  exact runFrom_bound_of_active_return A tape s _ _ 40 5 rfl hr.1 h.2

end SchurFormal.AdjointVM
