module
public import Schur.BoundaryScanExecution
public import Schur.MachineNaturalBounds
public import Schur.LoopPrefixTools
public section
namespace SchurFormal.BoundaryScanVM
open SchurFormal.Operational NativeControl.Compiler
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false

theorem boundary_literal_bound (M : ℕ) (hM : 2 ≤ M) :
    NativeLiteralBound boundaryScanProgram M := by
  intro pc dst k next hc
  fin_cases pc <;> simp only [boundaryScanProgram] at hc <;> cases hc <;> omega

theorem zeroAfter_naturals (s : MachineState boundaryScanProgram) (marker i M : ℕ)
    (h : ∀r,s.naturals r ≤ M) (hi : i+1 ≤ M) (haddr : marker+i ≤ M) :
    ∀r,(zeroAfter s marker i).naturals r ≤ M := by
  intro r
  simp only [zeroAfter,Function.update_apply]
  split_ifs <;> first | omega | exact h r

theorem setupAfter_naturals (s : MachineState boundaryScanProgram) (start M : ℕ)
    (hM : 2 ≤ M) (h : ∀r,s.naturals r ≤ M) (hstart : start+1 ≤ M) :
    ∀r,(setupAfter s start).naturals r ≤ M := by
  intro r
  simp only [setupAfter,Function.update_apply]
  split_ifs <;> first | omega | exact h r

theorem scan_prefix_total {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (n marker i fuel M : ℕ) (s : MachineState boundaryScanProgram)
    (h : Ready s n marker i) (hFuel : i+fuel=n+1) (hM : 2 ≤ M)
    (hInit : ∀r,s.naturals r ≤ M) (hn : n+1 ≤ M) (haddr : marker+n ≤ M) :
    ∃T,T ≤ 5*fuel+2 ∧
      (runFrom boundaryScanProgram A tape s T).pc=15 ∧
      (runFrom boundaryScanProgram A tape s T).status=.running ∧
      ∀t,t ≤ T → ∀r,(runFrom boundaryScanProgram A tape s t).naturals r ≤ M^(2^6) := by
  induction fuel generalizing s i with
  | zero =>
    refine ⟨2,by omega,?_,?_,?_⟩
    · rw [abort_steps A tape s n marker i h (by omega)]; rfl
    · rw [abort_steps A tape s n marker i h (by omega)]; exact h.status
    · intro t ht r
      exact (runFrom_prefix_naturals_bound A tape s M 2 hM (boundary_literal_bound M hM)
        hInit t ht r).trans (Nat.pow_le_pow_right (by omega) (by decide))
  | succ fuel ih =>
    have hi : i ≤ n := by omega
    by_cases hz : realValue (s.memory (marker+i))=0
    · have hNext := zeroAfter_naturals s marker i M hInit (by omega) (by omega)
      obtain ⟨T,hT,hpc,hs,hPrefix⟩ :=
        ih (i+1) (zeroAfter s marker i) (zeroAfter_ready s n marker i h) (by omega) hNext
      have hFirst : ∀t,t ≤ 5 → ∀r,(runFrom boundaryScanProgram A tape s t).naturals r ≤ M^(2^6) := by
        intro t ht r
        exact (runFrom_prefix_naturals_bound A tape s M 5 hM (boundary_literal_bound M hM)
          hInit t ht r).trans (Nat.pow_le_pow_right (by omega) (by decide))
      have hRun := zero_steps A tape s n marker i h hi hz
      refine ⟨5+T,by omega,?_,?_,?_⟩
      · rw [MultiplyVM.runFrom_add,hRun]; exact hpc
      · rw [MultiplyVM.runFrom_add,hRun]; exact hs
      · exact prefix_naturals_append A tape s (zeroAfter s marker i) 5 T (M^(2^6)) hRun hFirst hPrefix
    · refine ⟨6,by omega,?_,?_,?_⟩
      · rw [success_steps A tape s n marker i h hi hz]; rfl
      · rw [success_steps A tape s n marker i h hi hz]; exact h.status
      · exact runFrom_prefix_naturals_bound A tape s M 6 hM (boundary_literal_bound M hM) hInit

theorem boundary_entry_prefix_naturals {inputOrder cap : ℕ}
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap→Bool)
    (s : MachineState boundaryScanProgram) (n marker start M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hn : s.naturals 0=n)
    (hm : s.naturals 3=marker) (hstart : s.naturals 4=start)
    (hreal : realValue (s.reals 0)=0) (hstartBound : start ≤ n)
    (hM : 2 ≤ M) (hInit : ∀r,s.naturals r ≤ M)
    (hnBound : n+1 ≤ M) (haddr : marker+n ≤ M) :
    ∃T,T ≤ 5*(n-start)+5 ∧
      (runFrom boundaryScanProgram A tape s T).pc=15 ∧
      (runFrom boundaryScanProgram A tape s T).status=.running ∧
      (∀t,t ≤ T → ∀r,(runFrom boundaryScanProgram A tape s t).naturals r ≤ M^(2^6)) ∧
      ∀t,t < T → (runFrom boundaryScanProgram A tape s t).pc≠15 := by
  have hSetup := setup_steps A tape s start hpc hs hstart
  have hReady := setup_ready s n marker start hs hn hm hreal
  have hNext := setupAfter_naturals s start M hM hInit (by omega)
  obtain ⟨T,hT,hret,hs',hPrefix⟩ :=
    scan_prefix_total A tape n marker (start+1) (n-start) M (setupAfter s start) hReady
      (by omega) hM hNext hnBound haddr
  have hFirst : ∀t,t ≤ 3 → ∀r,(runFrom boundaryScanProgram A tape s t).naturals r ≤ M^(2^6) := by
    intro t ht r
    exact (runFrom_prefix_naturals_bound A tape s M 3 hM (boundary_literal_bound M hM)
      hInit t ht r).trans (Nat.pow_le_pow_right (by omega) (by decide))
  have hActive : (runFrom boundaryScanProgram A tape s (3+T)).status=.running := by
    rw [MultiplyVM.runFrom_add,hSetup]; exact hs'
  refine ⟨3+T,by omega,?_,hActive,?_,?_⟩
  · rw [MultiplyVM.runFrom_add,hSetup]; exact hret
  · exact prefix_naturals_append A tape s (setupAfter s start) 3 T (M^(2^6)) hSetup hFirst hPrefix
  · exact runFrom_prefix_avoids_halt A tape s _ hActive 15 8 rfl
end SchurFormal.BoundaryScanVM
