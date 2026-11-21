module
public import Schur.NativeSubroutineBounds
public import Schur.NativeFinitePrefixBounds
public import Schur.NativePowerTwoBounds
public import Schur.NativeSelectorMagnitude
public import Schur.NativeSqrtBounds

public section
namespace SchurFormal.NativeControl.Compiler
open SchurFormal.Operational
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

theorem runFrom_bound_of_active_return {P : Program} {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState P) (steps M : ℕ) (ret : Fin (P.extraLabels+1))
    (out : Fin (P.extraNaturals+3)) (hcode : P.code ret=.halt out)
    (hret : (runFrom P A tape s steps).pc=ret)
    (hprefix : ∀t ≤ steps,∀r,(runFrom P A tape s t).naturals r ≤ M) :
    ∀t,∀r,(runFrom P A tape s t).naturals r ≤ M := by
  intro t r
  by_cases ht : t ≤ steps
  · exact hprefix t ht r
  · have hle : steps ≤ t := by omega
    have hc : P.code (runFrom P A tape s steps).pc=.halt out := by rw [hret];exact hcode
    have hn:=runFrom_halt_naturals A tape (runFrom P A tape s steps) out hc (t-steps)
    have hrun : runFrom P A tape s t=runFrom P A tape (runFrom P A tape s steps) (t-steps) := by
      nth_rw 1 [show t=steps+(t-steps) by omega]
      rw [runFrom_add]
    rw [hrun,congrFun hn r]
    exact hprefix steps le_rfl r

theorem power_entry_all_naturals_bound {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState PowerTwoVM.powerProgram) (u M : ℕ)
    (hpc : s.pc=0) (hs : s.status=.running) (hu : s.naturals 3=u)
    (hM : ∀r,s.naturals r ≤ M) (hbudget : u+2+2^u ≤ M) :
    ∀t,∀r,(runFrom PowerTwoVM.powerProgram A tape s t).naturals r ≤ M := by
  have hU2 : u+2 ≤ M := (Nat.le_add_right (u+2) (2^u)).trans hbudget
  have hp : 2^u ≤ M := (Nat.le_add_left (2^u) (u+2)).trans hbudget
  apply runFrom_bound_of_active_return A tape s (3*u+5) M 7 5 rfl
    (PowerTwoVM.power_evaluate_entry A tape s u hpc hs hu).1
  intro t ht
  exact PowerTwoVM.power_entry_prefix_nat_bound A tape s u M t hpc hs hu hM
    (by omega) (by omega) hp ht

theorem selector_entry_all_naturals_bound {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState SelectorVM.selectorProgram) (u v k M : ℕ)
    (hu0 : 0<u) (hv0 : 0<v) (hk : 0<k)
    (hpc : s.pc=0) (hs : s.status=.running)
    (hu : s.naturals 0=u) (hv : s.naturals 3=v) (hb : s.naturals 4=2^k)
    (hM : ∀r,s.naturals r ≤ M) (hbudget : 2^k*u*(v+1) ≤ M) :
    ∀t,∀r,(runFrom SelectorVM.selectorProgram A tape s t).naturals r ≤ M := by
  have hr:=SelectorVM.rationalRoot_program_returns A tape u v k hu0 hv0 hk s hpc hs hu hv hb
  apply runFrom_bound_of_active_return A tape s (4*SelectorVM.rationalRootExponent u v k+5)
    M 9 5 rfl hr.2.1
  intro t ht
  exact SelectorVM.rationalRoot_entry_prefix_nat_bound A tape s u v k M t
    hu0 hv0 hk hpc hs hu hv hb hM hbudget ht

theorem fixedEvaluator_all_naturals_bound
    {value : (Fin 3 → ℕ) → ℕ} {safe : (Fin 3 → ℕ) → Prop}
    {cost : (Fin 3 → ℕ) → ℕ} (ev : Evaluator value safe cost)
    (hpure : ∀pc,NativeOnly (ev.program.code pc))
    (args : Fin 3 → ℕ) (hSafe : safe args) (T : ℕ) (hT : cost args ≤ T)
    {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState ev.program) (hpc : s.pc=0) (hs : s.status=.running)
    (hargs : ∀i,s.naturals (inputRegister ev.program i)=args i)
    (B : ℕ) (hB : 2 ≤ B) (hL : NativeLiteralBound ev.program B)
    (hM : ∀r,s.naturals r ≤ B) :
    ∀t,∀r,(runFrom ev.program A tape s t).naturals r ≤ B^(2^T) := by
  obtain ⟨steps,hsteps,hres⟩:=ev.correct args hSafe A tape s hpc hs hargs
  apply runFrom_bound_of_active_return A tape s steps _ ev.returnPC ev.output
    ev.returnCode hres.pc
  intro t ht
  exact runFrom_native_prefix_naturals_bound A tape s B T hpure hB hL hM t
    (ht.trans (hsteps.trans hT))

#print axioms runFrom_bound_of_active_return
#print axioms power_entry_all_naturals_bound
#print axioms selector_entry_all_naturals_bound
#print axioms fixedEvaluator_all_naturals_bound
end SchurFormal.NativeControl.Compiler
