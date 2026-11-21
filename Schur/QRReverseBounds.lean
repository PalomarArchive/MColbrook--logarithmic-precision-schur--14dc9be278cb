module
public import Schur.QRReverseExecution
public import Schur.MachineNaturalBounds
public import Schur.NativeReturnBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.QRReverseVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem reverse_literal_bound (M : ℕ) (hM : 2≤M) : NativeLiteralBound reverseProgram M := by
  intro pc dst k next hc
  fin_cases pc <;> simp only [reverseProgram] at hc <;> cases hc <;> omega

theorem reverse_initialized_naturals (s : MachineState reverseProgram) (b M : ℕ)
    (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M) :
    ∀ r,(reverseInitialize s b).naturals r≤M := by
  intro r
  simp only [reverseInitialize,Function.update_apply]
  split_ifs <;> first | omega | exact hNat r

theorem reverse_iteration_naturals (s : MachineState reverseProgram)
    (b width src srcStride dst dstStride mode i M : ℕ)
    (hNat : ∀ r,s.naturals r≤M) (hi : i<width) (hw : width≤M)
    (hsrc : src+srcStride*width+1≤M) (hdst : dst+dstStride*width+1≤M) :
    ∀ r,(reverseIteration s b width src srcStride dst dstStride mode i).naturals r≤M := by
  have hp := Nat.mul_le_mul_left srcStride (show width-1-i≤width by omega)
  have hq := Nat.mul_le_mul_left dstStride (show i≤width by omega)
  intro r
  simp only [reverseIteration,Function.update_apply]
  split_ifs <;> first | omega | exact hNat r

theorem reverse_after_naturals (s : MachineState reverseProgram)
    (b width src srcStride dst dstStride mode i k M : ℕ)
    (hNat : ∀ r,s.naturals r≤M) (hi : i+k≤width) (hw : width≤M)
    (hsrc : src+srcStride*width+1≤M) (hdst : dst+dstStride*width+1≤M) :
    ∀ r,(reverseAfter b width src srcStride dst dstStride mode i s k).naturals r≤M := by
  induction k with
  | zero => exact hNat
  | succ k ih =>
    exact reverse_iteration_naturals _ b width src srcStride dst dstStride mode (i+k) M
      (ih (by omega)) (by omega) hw hsrc hdst

theorem reverse_loop_prefix_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState reverseProgram) (b width src srcStride dst dstStride mode i k M : ℕ)
    (h : ReverseReady s b width src srcStride dst dstStride mode i)
    (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M) (hi : i+k≤width) (hw : width≤M)
    (hsrc : src+srcStride*width+1≤M) (hdst : dst+dstStride*width+1≤M) :
    ∀ t,t≤reverseCost mode*k → ∀ r,(runFrom reverseProgram A tape s t).naturals r≤M^(2^16) := by
  have hc : reverseCost mode=15 ∨ reverseCost mode=16 := by
    unfold reverseCost
    split <;> simp
  rcases hc with hc | hc
  · intro t ht r
    let q := t/15
    let rem := t%15
    have hq : q≤k := by rw [hc] at ht;dsimp [q];omega
    have hrem : rem≤16 := by dsimp [rem];omega
    have he : t=reverseCost mode*q+rem := by rw [hc];dsimp [q,rem];omega
    have hb := reverse_after_naturals s b width src srcStride dst dstStride mode i q M
      hNat (by omega) hw hsrc hdst
    have hr := reverse_loop_steps A tape s b width src srcStride dst dstStride mode i q h (by omega)
    rw [he,runFrom_add,hr]
    exact runFrom_prefix_naturals_bound A tape _ M 16 hM
      (reverse_literal_bound M hM) hb rem hrem r
  · intro t ht r
    let q := t/16
    let rem := t%16
    have hq : q≤k := by rw [hc] at ht;dsimp [q];omega
    have hrem : rem≤16 := by dsimp [rem];omega
    have he : t=reverseCost mode*q+rem := by rw [hc];dsimp [q,rem];omega
    have hb := reverse_after_naturals s b width src srcStride dst dstStride mode i q M
      hNat (by omega) hw hsrc hdst
    have hr := reverse_loop_steps A tape s b width src srcStride dst dstStride mode i q h (by omega)
    rw [he,runFrom_add,hr]
    exact runFrom_prefix_naturals_bound A tape _ M 16 hM
      (reverse_literal_bound M hM) hb rem hrem r

theorem reverse_entry_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState reverseProgram) (b width src srcStride dst dstStride mode M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 3=width) (hsr : s.naturals 4=src)
    (hss : s.naturals 5=srcStride) (hd : s.naturals 6=dst)
    (hds : s.naturals 7=dstStride) (hmode : s.naturals 8=mode)
    (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M)
    (hsrc : src+srcStride*width+1≤M) (hdst : dst+dstStride*width+1≤M) :
    (∀ r,(runFrom reverseProgram A tape s (reverseCost mode*width+5)).naturals r≤M) ∧
      ∀ t,t≤reverseCost mode*width+5 → ∀ r,(runFrom reverseProgram A tape s t).naturals r≤M^(2^16) := by
  let pre := reverseInitialize s b
  let mid := reverseAfter b width src srcStride dst dstStride mode 0 pre width
  have hInit := reverse_initialize_steps A tape s b hpc hs hp
  have hPre := reverse_initialized_naturals s b M hM hNat
  have hw : width≤M := by rw [← hm];exact hNat 3
  have hReady := reverse_initialize_ready s b width src srcStride dst dstStride mode
    hs hp hm hsr hss hd hds hmode
  have hRun := reverse_loop_steps A tape pre b width src srcStride dst dstStride mode 0 width
    hReady (by omega)
  have hMid := reverse_after_naturals pre b width src srcStride dst dstStride mode 0 width M
    hPre (by omega) hw hsrc hdst
  have hr := reverse_after_ready pre b width src srcStride dst dstStride mode 0 hReady width
  constructor
  · rw [reverse_entry_steps A tape s b width src srcStride dst dstStride mode
      hpc hs hp hm hsr hss hd hds hmode]
    exact hMid
  · have hFirst : ∀ t,t≤4 → ∀ r,(runFrom reverseProgram A tape s t).naturals r≤M^(2^16) := by
      intro t ht r
      exact (runFrom_prefix_naturals_bound A tape s M 4 hM (reverse_literal_bound M hM)
        hNat t ht r).trans (Nat.pow_le_pow_right (by omega) (by decide))
    have hLoop := reverse_loop_prefix_naturals A tape pre b width src srcStride dst dstStride mode
      0 width M hReady hM hPre (by omega) hw hsrc hdst
    have hLast : ∀ t,t≤1 → ∀ r,(runFrom reverseProgram A tape mid t).naturals r≤M^(2^16) := by
      intro t ht r
      exact (runFrom_prefix_naturals_bound A tape mid M 1 hM (reverse_literal_bound M hM)
        hMid t ht r).trans (Nat.pow_le_pow_right (by omega) (by decide))
    have hRest := prefix_naturals_append A tape pre mid (reverseCost mode*width) 1 (M^(2^16))
      hRun hLoop hLast
    have hAll := prefix_naturals_append A tape s pre 4 (reverseCost mode*width+1) (M^(2^16))
      hInit hFirst hRest
    simpa only [show 4+(reverseCost mode*width+1)=reverseCost mode*width+5 by omega] using hAll

theorem reverse_all_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState reverseProgram) (b width src srcStride dst dstStride mode M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 3=width) (hsr : s.naturals 4=src)
    (hss : s.naturals 5=srcStride) (hd : s.naturals 6=dst)
    (hds : s.naturals 7=dstStride) (hmode : s.naturals 8=mode)
    (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M)
    (hsrc : src+srcStride*width+1≤M) (hdst : dst+dstStride*width+1≤M) :
    ∀ t,∀ r,(runFrom reverseProgram A tape s t).naturals r≤M^(2^16) := by
  have h := reverse_entry_natural_bounds A tape s b width src srcStride dst dstStride mode M
    hpc hs hp hm hsr hss hd hds hmode hM hNat hsrc hdst
  have hr := reverse_entry_return A tape s b width src srcStride dst dstStride mode
    hpc hs hp hm hsr hss hd hds hmode
  exact runFrom_bound_of_active_return A tape s _ _ 25 0 rfl hr.1 h.2

end SchurFormal.QRReverseVM
