module
public import Schur.InputMatrixProgram
public import Schur.MachineNaturalBounds
public section
namespace SchurFormal.InputMatrixVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem input_literal_bound (M : ℕ) (hM : 2≤M) : NativeLiteralBound inputProgram M := by
  intro pc dst k next hc
  fin_cases pc <;> simp only [inputProgram] at hc <;> cases hc <;> omega

theorem setupAfter_naturals (s : MachineState inputProgram) (M : ℕ) (hM : 2≤M)
    (h : ∀r,s.naturals r≤M) : ∀r,(setupAfter s).naturals r≤M := by
  intro r
  simp only [setupAfter,Function.update_apply]
  split_ifs <;> first | omega | exact h r

theorem stepAfter_naturals {n : ℕ} (b : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (s : MachineState inputProgram) (count base i M : ℕ)
    (h : ∀r,s.naturals r≤M) (hi : i<count) (hcap : base+count≤M) :
    ∀r,(stepAfter b A s base i).naturals r≤M := by
  intro r
  simp only [stepAfter,Function.update_apply]
  split_ifs <;> first | omega | exact h r

theorem loopAfter_naturals {n : ℕ} (b : ℕ) (A : Matrix (Fin n) (Fin n) ℂ)
    (s : MachineState inputProgram) (count base i k M : ℕ)
    (h : ∀r,s.naturals r≤M) (hi : i+k≤count) (hcap : base+count≤M) :
    ∀r,(loopAfter b A s base i k).naturals r≤M := by
  induction k generalizing s i with
  | zero=>exact h
  | succ k ih=>
    exact ih (stepAfter b A s base i) (i+1)
      (stepAfter_naturals b A s count base i M h (by omega) hcap) (by omega)

theorem loop_prefix_naturals {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (tape : Fin cap → Bool) (s : MachineState inputProgram)
    (b count base i k M : ℕ) (hReady : Ready s b count base i) (hM : 2≤M)
    (h : ∀r,s.naturals r≤M) (hi : i+k≤count) (hcap : base+count≤M) :
    ∀t,t≤5*k → ∀r,(runFrom inputProgram A tape s t).naturals r≤M^(2^5) := by
  induction k generalizing s i with
  | zero=>
    intro t ht r
    have he:t=0:=by omega
    rw [he]
    exact (h r).trans (Nat.le_self_pow (by decide) M)
  | succ k ih=>
    intro t ht r
    by_cases hsmall:t≤5
    · exact runFrom_prefix_naturals_bound A tape s M 5 hM
        (input_literal_bound M hM) h t hsmall r
    · have hNext:=stepAfter_naturals b A s count base i M h (by omega) hcap
      have hRec:=ih (stepAfter b A s base i) (i+1)
        (stepAfter_ready A s b count base i hReady)
        hNext (by omega) (t-5) (by omega) r
      have hSplit : runFrom inputProgram A tape s t=
          runFrom inputProgram A tape (stepAfter b A s base i) (t-5) := by
        calc
          _=runFrom inputProgram A tape s (5+(t-5)):=by congr 1;omega
          _=_:=by rw [MultiplyVM.runFrom_add,step_steps A tape s b count base i hReady (by omega)]
      rw [hSplit]
      exact hRec

theorem input_prefix_naturals {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (tape : Fin cap → Bool) (s : MachineState inputProgram) (b count base M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hp : s.precision=some b)
    (hc : s.naturals 3=count) (hb : s.naturals 4=base)
    (hM : 2≤M) (h : ∀r,s.naturals r≤M) (hcap : base+count≤M) :
    ∀t,t≤5*count+3 → ∀r,(runFrom inputProgram A tape s t).naturals r≤M^(2^5) := by
  intro t ht r
  have hLiteral:=input_literal_bound M hM
  by_cases hsmall:t≤2
  · exact (runFrom_prefix_naturals_bound A tape s M 2 hM hLiteral h t hsmall r).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have hSetup:=setup_steps A tape s hpc hs
  have hReady:=setup_ready s b count base hs hp hc hb
  have hSetupBound:=setupAfter_naturals s M hM h
  by_cases hloop:t≤2+5*count
  · have hRec:=loop_prefix_naturals A tape (setupAfter s) b count base 0 count M
      hReady hM hSetupBound (by omega) hcap (t-2) (by omega) r
    have hSplit : runFrom inputProgram A tape s t=
        runFrom inputProgram A tape (setupAfter s) (t-2) := by
      calc
        _=runFrom inputProgram A tape s (2+(t-2)):=by congr 1;omega
        _=_:=by rw [MultiplyVM.runFrom_add,hSetup]
    rw [hSplit]
    exact hRec
  · have he:t=5*count+3:=by omega
    rw [he,input_steps A tape s b count base hpc hs hp hc hb]
    have hEnd:=loopAfter_naturals b A (setupAfter s) count base 0 count M
      hSetupBound (by omega) hcap r
    exact hEnd.trans (Nat.le_self_pow (by decide) M)

end SchurFormal.InputMatrixVM
