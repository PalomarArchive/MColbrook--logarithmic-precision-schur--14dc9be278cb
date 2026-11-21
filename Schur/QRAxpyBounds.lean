module
public import Schur.QRAxpyExecution
public import Schur.MachineNaturalBounds
public import Schur.NativeReturnBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.QRAxpyVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem axpy_literal_bound (M : ℕ) (hM : 2≤M) : NativeLiteralBound axpyProgram M := by
  intro pc dst k next hc
  fin_cases pc <;> simp only [axpyProgram] at hc <;> cases hc <;> omega

theorem axpy_initialized_naturals (s : MachineState axpyProgram) (M : ℕ)
    (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M) :
    ∀ r,(axpyInitialize s).naturals r≤M := by
  intro r
  simp only [axpyInitialize,Function.update_apply]
  split_ifs <;> first | omega | exact hNat r

theorem axpy_iteration_naturals (s : MachineState axpyProgram)
    (b width wb ws yb ys ob os i M : ℕ)
    (hNat : ∀ r,s.naturals r≤M) (hi : i<width) (hw : width≤M)
    (hwb : wb+ws*width+1≤M) (hyb : yb+ys*width+1≤M) (hob : ob+os*width+1≤M) :
    ∀ r,(axpyIteration s b wb ws yb ys ob os i).naturals r≤M := by
  have h1 := Nat.mul_le_mul_left ws (show i≤width by omega)
  have h2 := Nat.mul_le_mul_left ys (show i≤width by omega)
  have h3 := Nat.mul_le_mul_left os (show i≤width by omega)
  intro r
  simp only [axpyIteration,Function.update_apply]
  split_ifs <;> first | omega | exact hNat r

theorem axpy_after_naturals (s : MachineState axpyProgram)
    (b width wb ws yb ys ob os i k M : ℕ)
    (hNat : ∀ r,s.naturals r≤M) (hi : i+k≤width) (hw : width≤M)
    (hwb : wb+ws*width+1≤M) (hyb : yb+ys*width+1≤M) (hob : ob+os*width+1≤M) :
    ∀ r,(axpyAfter b wb ws yb ys ob os i s k).naturals r≤M := by
  induction k with
  | zero => exact hNat
  | succ k ih =>
    exact axpy_iteration_naturals _ b width wb ws yb ys ob os (i+k) M
      (ih (by omega)) (by omega) hw hwb hyb hob

theorem axpy_loop_prefix_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState axpyProgram) (b width wb ws yb ys ob os i k M : ℕ)
    (h : AxpyReady s b width wb ws yb ys ob os i)
    (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M) (hi : i+k≤width) (hw : width≤M)
    (hwb : wb+ws*width+1≤M) (hyb : yb+ys*width+1≤M) (hob : ob+os*width+1≤M) :
    ∀ t,t≤25*k → ∀ r,(runFrom axpyProgram A tape s t).naturals r≤M^(2^25) := by
  intro t ht r
  let q := t/25
  let rem := t%25
  have hq : q≤k := by dsimp [q];omega
  have hrem : rem≤25 := by dsimp [rem];omega
  have he : t=25*q+rem := by dsimp [q,rem];omega
  have hb := axpy_after_naturals s b width wb ws yb ys ob os i q M
    hNat (by omega) hw hwb hyb hob
  have hr := axpy_loop_steps A tape s b width wb ws yb ys ob os i q h (by omega)
  rw [he,runFrom_add,hr]
  exact runFrom_prefix_naturals_bound A tape _ M 25 hM
    (axpy_literal_bound M hM) hb rem hrem r

theorem axpy_entry_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState axpyProgram) (b width wb ws yb ys ob os M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 3=width) (hwbr : s.naturals 4=wb) (hws : s.naturals 5=ws)
    (hybr : s.naturals 6=yb) (hys : s.naturals 7=ys)
    (hobr : s.naturals 8=ob) (hos : s.naturals 9=os)
    (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M)
    (hwb : wb+ws*width+1≤M) (hyb : yb+ys*width+1≤M) (hob : ob+os*width+1≤M) :
    (∀ r,(runFrom axpyProgram A tape s (25*width+4)).naturals r≤M) ∧
      ∀ t,t≤25*width+4 → ∀ r,(runFrom axpyProgram A tape s t).naturals r≤M^(2^25) := by
  let pre := axpyInitialize s
  let mid := axpyAfter b wb ws yb ys ob os 0 pre width
  have hInit := axpy_initialize_steps A tape s hpc hs
  have hPre := axpy_initialized_naturals s M hM hNat
  have hw : width≤M := by rw [← hm];exact hNat 3
  have hReady := axpy_initialize_ready s b width wb ws yb ys ob os
    hs hp hm hwbr hws hybr hys hobr hos
  have hRun := axpy_loop_steps A tape pre b width wb ws yb ys ob os 0 width hReady (by omega)
  have hMid := axpy_after_naturals pre b width wb ws yb ys ob os 0 width M
    hPre (by omega) hw hwb hyb hob
  constructor
  · rw [axpy_entry_steps A tape s b width wb ws yb ys ob os hpc hs hp hm hwbr hws hybr hys hobr hos]
    exact hMid
  · have hFirst : ∀ t,t≤3 → ∀ r,(runFrom axpyProgram A tape s t).naturals r≤M^(2^25) := by
      intro t ht r
      exact (runFrom_prefix_naturals_bound A tape s M 3 hM (axpy_literal_bound M hM)
        hNat t ht r).trans (Nat.pow_le_pow_right (by omega) (by decide))
    have hLoop := axpy_loop_prefix_naturals A tape pre b width wb ws yb ys ob os 0 width M
      hReady hM hPre (by omega) hw hwb hyb hob
    have hLast : ∀ t,t≤1 → ∀ r,(runFrom axpyProgram A tape mid t).naturals r≤M^(2^25) := by
      intro t ht r
      exact (runFrom_prefix_naturals_bound A tape mid M 1 hM (axpy_literal_bound M hM)
        hMid t ht r).trans (Nat.pow_le_pow_right (by omega) (by decide))
    have hRest := prefix_naturals_append A tape pre mid (25*width) 1 (M^(2^25))
      hRun hLoop hLast
    have hAll := prefix_naturals_append A tape s pre 3 (25*width+1) (M^(2^25))
      hInit hFirst hRest
    simpa only [show 3+(25*width+1)=25*width+4 by omega] using hAll

theorem axpy_all_naturals {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState axpyProgram) (b width wb ws yb ys ob os M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hm : s.naturals 3=width) (hwbr : s.naturals 4=wb) (hws : s.naturals 5=ws)
    (hybr : s.naturals 6=yb) (hys : s.naturals 7=ys)
    (hobr : s.naturals 8=ob) (hos : s.naturals 9=os)
    (hM : 2≤M) (hNat : ∀ r,s.naturals r≤M)
    (hwb : wb+ws*width+1≤M) (hyb : yb+ys*width+1≤M) (hob : ob+os*width+1≤M) :
    ∀ t,∀ r,(runFrom axpyProgram A tape s t).naturals r≤M^(2^25) := by
  have h := axpy_entry_natural_bounds A tape s b width wb ws yb ys ob os M
    hpc hs hp hm hwbr hws hybr hys hobr hos hM hNat hwb hyb hob
  have hr := axpy_entry_return A tape s b width wb ws yb ys ob os
    hpc hs hp hm hwbr hws hybr hys hobr hos
  exact runFrom_bound_of_active_return A tape s _ _ 40 0 rfl hr.1 h.2

end SchurFormal.QRAxpyVM
