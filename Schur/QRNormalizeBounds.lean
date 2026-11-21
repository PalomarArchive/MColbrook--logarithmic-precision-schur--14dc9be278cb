module
public import Schur.QRNormalizeExecution
public import Schur.MachineNaturalBounds
public import Schur.NativeReturnBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.QRNormalizeVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

theorem normalize_literal_bound (M : ℕ) (hM:2≤M) : NativeLiteralBound normalizeProgram M := by
  intro pc dst k next hc
  fin_cases pc <;> simp only [normalizeProgram] at hc <;> cases hc <;> omega

theorem normalize_initialize_naturals (s : MachineState normalizeProgram) (b M : ℕ)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) :
    ∀r,(normalizeInitialize s b).naturals r≤M := by
  intro r
  simp only [normalizeInitialize,Function.update_apply]
  split_ifs <;> first | omega | exact hNat r

theorem normalize_iteration_naturals (s : MachineState normalizeProgram)
    (b width src dst i M : ℕ) (hNat:∀r,s.naturals r≤M) (hi:i<width)
    (hsrc:src+2*width≤M) (hdst:dst+2*width≤M) :
    ∀r,(normalizeIteration s b src dst i).naturals r≤M := by
  intro r
  simp only [normalizeIteration,Function.update_apply]
  split_ifs <;> first | omega | exact hNat r

theorem normalize_after_naturals (s : MachineState normalizeProgram)
    (b width src dst i k M : ℕ) (hNat:∀r,s.naturals r≤M) (hi:i+k≤width)
    (hsrc:src+2*width≤M) (hdst:dst+2*width≤M) :
    ∀r,(normalizeAfter b src dst i s k).naturals r≤M := by
  revert hi
  induction k with
  | zero=>intro _;exact hNat
  | succ k ih=>
    intro hi
    exact normalize_iteration_naturals (normalizeAfter b src dst i s k)
      b width src dst (i+k) M (ih (by omega)) (by omega) hsrc hdst

theorem normalize_loop_prefix_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normalizeProgram) (b width src dst i k M : ℕ) (d : ℝ)
    (h:NormalizeReady s b width src dst i d) (hd:d≠0)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M) (hi:i+k≤width)
    (hsrc:src+2*width≤M) (hdst:dst+2*width≤M) :
    ∀t,t≤14*k → ∀r,(runFrom normalizeProgram A tape s t).naturals r≤M^(2^14) := by
  intro t ht r
  let q:=t/14
  let rem:=t%14
  have hq:q≤k:=by dsimp [q];omega
  have hrem:rem≤14:=by dsimp [rem];omega
  have hEq:t=14*q+rem:=by dsimp [q,rem];omega
  have hBoundary:=normalize_after_naturals s b width src dst i q M
    hNat (by omega) hsrc hdst
  have hRun:=normalize_loop_steps A tape s b width src dst i q d h (by omega) hd
  rw [hEq,runFrom_add,hRun]
  exact runFrom_prefix_naturals_bound A tape _ M 14 hM
    (normalize_literal_bound M hM) hBoundary rem hrem r

theorem normalize_entry_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState normalizeProgram) (b width src dst M : ℕ)
    (hpc:s.pc=0) (hs:s.status=.running) (hp:s.precision=some b)
    (hw:s.naturals 3=width) (hsr:s.naturals 4=src) (hds:s.naturals 5=dst)
    (hM:2≤M) (hNat:∀r,s.naturals r≤M)
    (hsrc:src+2*width≤M) (hdst:dst+2*width≤M) :
    ∃steps,steps≤14*width+7 ∧
      (runFrom normalizeProgram A tape s steps).pc=23 ∧
      (runFrom normalizeProgram A tape s steps).status=.running ∧
      (∀r,(runFrom normalizeProgram A tape s steps).naturals r≤M) ∧
      ∀t,t≤steps → ∀r,(runFrom normalizeProgram A tape s t).naturals r≤M^(2^14) := by
  have hInitNat:=normalize_initialize_naturals s b M hM hNat
  by_cases hd:realValue (s.reals 2)=0
  · refine ⟨7,by omega,?_,?_,?_,?_⟩
    · rw [normalize_rejected_steps A tape s b hpc hs hp hd];rfl
    · rw [normalize_rejected_steps A tape s b hpc hs hp hd];exact hs
    · rw [normalize_rejected_steps A tape s b hpc hs hp hd]
      intro r
      simp only [normalizeRejected,Function.update_apply]
      split_ifs <;> first | omega | exact hInitNat r
    · intro t ht r
      exact (runFrom_prefix_naturals_bound A tape s M 7 hM
        (normalize_literal_bound M hM) hNat t ht r).trans
        (Nat.pow_le_pow_right (by omega) (by decide))
  · let p:=normalizeInitialize s b
    let z:=normalizeAfter b src dst 0 p width
    have hReady:=normalize_initialize_ready s b width src dst (realValue (s.reals 2))
      hs hp hw hsr hds rfl
    have hZNat:=normalize_after_naturals p b width src dst 0 width M hInitNat
      (by omega) hsrc hdst
    have hInit:=normalize_initialize_steps A tape s b hpc hs hp hd
    have hLoop:=normalize_loop_steps A tape p b width src dst 0 width
      (realValue (s.reals 2)) hReady (by omega) hd
    have hToZ:runFrom normalizeProgram A tape s (6+14*width)=z:=by
      rw [runFrom_add,hInit,hLoop]
    have hret:=normalize_entry_success_return A tape s b width src dst hpc hs hp hw hsr hds hd
    refine ⟨14*width+7,le_rfl,hret.1,hret.2.1,?_,?_⟩
    · rw [normalize_entry_steps A tape s b width src dst hpc hs hp hw hsr hds hd]
      exact hZNat
    · have hFirst:∀t,t≤6 → ∀r,(runFrom normalizeProgram A tape s t).naturals r≤M^(2^14):=by
        intro t ht r
        exact (runFrom_prefix_naturals_bound A tape s M 6 hM
          (normalize_literal_bound M hM) hNat t ht r).trans
          (Nat.pow_le_pow_right (by omega) (by decide))
      have hMid:=normalize_loop_prefix_naturals A tape p b width src dst 0 width M
        (realValue (s.reals 2)) hReady hd hM hInitNat (by omega) hsrc hdst
      have hFirstTwo:=prefix_naturals_append A tape s p 6 (14*width) (M^(2^14))
        hInit hFirst hMid
      have hLast:∀t,t≤1 → ∀r,(runFrom normalizeProgram A tape z t).naturals r≤M^(2^14):=by
        intro t ht r
        exact (runFrom_prefix_naturals_bound A tape z M 1 hM
          (normalize_literal_bound M hM) hZNat t ht r).trans
          (Nat.pow_le_pow_right (by omega) (by decide))
      have hAll:=prefix_naturals_append A tape s z (6+14*width) 1 (M^(2^14))
        hToZ hFirstTwo hLast
      intro t ht r
      exact hAll t (by omega) r

end SchurFormal.QRNormalizeVM

