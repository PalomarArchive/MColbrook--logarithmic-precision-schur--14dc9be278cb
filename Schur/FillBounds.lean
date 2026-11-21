module
public import Schur.FillProgram
public import Schur.MachineNaturalBounds
public section
namespace SchurFormal.FillVM
open SchurFormal.Operational NativeControl.Compiler
set_option backward.isDefEq.respectTransparency false

theorem fill_literal_bound (M : ℕ) (hM : 2 ≤ M) : NativeLiteralBound fillProgram M := by
  intro pc dst k next hc
  fin_cases pc <;> simp only [fillProgram] at hc <;> cases hc <;> omega

theorem setupAfter_naturals (s : MachineState fillProgram) (M : ℕ) (hM : 2 ≤ M)
    (h : ∀ r,s.naturals r ≤ M) : ∀ r,(setupAfter s).naturals r ≤ M := by
  intro r
  simp only [setupAfter,Function.update_apply]
  split_ifs <;> first | omega | exact h r

theorem stepAfter_naturals (s : MachineState fillProgram) (count base i M : ℕ)
    (h : ∀ r,s.naturals r ≤ M) (hi : i < count) (hcap : base+count ≤ M) :
    ∀ r,(stepAfter s base i).naturals r ≤ M := by
  intro r
  simp only [stepAfter,Function.update_apply]
  split_ifs <;> first | omega | exact h r

theorem loopAfter_naturals (s : MachineState fillProgram) (count base i k M : ℕ)
    (h : ∀ r,s.naturals r ≤ M) (hi : i+k ≤ count) (hcap : base+count ≤ M) :
    ∀ r,(loopAfter s base i k).naturals r ≤ M := by
  induction k generalizing s i with
  | zero => exact h
  | succ k ih =>
    exact ih (stepAfter s base i) (i+1)
      (stepAfter_naturals s count base i M h (by omega) hcap) (by omega)

theorem loop_prefix_naturals {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState fillProgram) (count base i k M : ℕ)
    (hReady : Ready s count base i) (hM : 2 ≤ M)
    (h : ∀ r,s.naturals r ≤ M) (hi : i+k ≤ count) (hcap : base+count ≤ M) :
    ∀ t,t ≤ 4*k → ∀ r,(runFrom fillProgram A tape s t).naturals r ≤ M^(2^4) := by
  induction k generalizing s i with
  | zero =>
    intro t ht r
    have he : t=0 := by omega
    rw [he]
    exact (h r).trans (Nat.le_self_pow (by decide) M)
  | succ k ih =>
    intro t ht r
    by_cases hsmall : t ≤ 4
    · exact runFrom_prefix_naturals_bound A tape s M 4 hM (fill_literal_bound M hM) h t hsmall r
    · have hNext := stepAfter_naturals s count base i M h (by omega) hcap
      have hRec := ih (stepAfter s base i) (i+1) (stepAfter_ready s count base i hReady)
        hNext (by omega) (t-4) (by omega) r
      have hSplit : runFrom fillProgram A tape s t=
          runFrom fillProgram A tape (stepAfter s base i) (t-4) := by
        calc
          _ = runFrom fillProgram A tape s (4+(t-4)) := by congr 1; omega
          _ = _ := by rw [MultiplyVM.runFrom_add,step_steps A tape s count base i hReady (by omega)]
      rw [hSplit]
      exact hRec

theorem fill_prefix_naturals {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState fillProgram) (count base M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hc : s.naturals 3=count) (hb : s.naturals 4=base)
    (hM : 2 ≤ M) (h : ∀ r,s.naturals r ≤ M) (hcap : base+count ≤ M) :
    ∀ t,t ≤ 4*count+3 → ∀ r,(runFrom fillProgram A tape s t).naturals r ≤ M^(2^4) := by
  intro t ht r
  have hLiteral := fill_literal_bound M hM
  by_cases hsmall : t ≤ 2
  · exact (runFrom_prefix_naturals_bound A tape s M 2 hM hLiteral h t hsmall r).trans
      (Nat.pow_le_pow_right (by omega) (by decide))
  have hSetup := setup_steps A tape s hpc hs
  have hReady := setup_ready s count base hs hc hb
  have hSetupBound := setupAfter_naturals s M hM h
  by_cases hloop : t ≤ 2+4*count
  · have hRec := loop_prefix_naturals A tape (setupAfter s) count base 0 count M hReady hM
      hSetupBound (by omega) hcap (t-2) (by omega) r
    have hSplit : runFrom fillProgram A tape s t=
        runFrom fillProgram A tape (setupAfter s) (t-2) := by
      calc
        _ = runFrom fillProgram A tape s (2+(t-2)) := by congr 1; omega
        _ = _ := by rw [MultiplyVM.runFrom_add,hSetup]
    rw [hSplit]
    exact hRec
  · have he : t=4*count+3 := by omega
    rw [he,fill_steps A tape s count base hpc hs hc hb]
    have hEnd := loopAfter_naturals (setupAfter s) count base 0 count M hSetupBound (by omega) hcap r
    exact hEnd.trans (Nat.le_self_pow (by decide) M)

end SchurFormal.FillVM
