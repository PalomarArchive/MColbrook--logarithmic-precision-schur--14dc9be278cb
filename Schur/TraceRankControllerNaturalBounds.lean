module
public import Schur.TraceRankControllerBounds
public import Schur.TraceRankControllerExecution
public import Schur.LoopPrefixTools
public import Schur.NativeReturnBounds
public section
namespace SchurFormal.TraceRankControllerVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

theorem start_prefix_naturals {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState rankProgram) (M : ℕ) (hpc : s.pc=0) (hs : s.status=.running)
    (hNat : ∀r,s.naturals r ≤ M) :
    ∀t,t ≤ 2 → ∀r,(runFrom rankProgram A tape s t).naturals r ≤ M := by
  intro t ht
  interval_cases t <;> intro r
  all_goals simp [runFrom,transition,hpc,hs,Function.update_apply]
  all_goals (try split_ifs) <;> first | exact hNat _ | omega

theorem bridge_prefix_naturals {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState rankProgram) (M : ℕ) (hpc : s.pc=34) (hs : s.status=.running)
    (hNat : ∀r,s.naturals r ≤ M) :
    ∀t,t ≤ 2 → ∀r,(runFrom rankProgram A tape s t).naturals r ≤ M := by
  intro t ht
  interval_cases t <;> intro r
  all_goals simpa [runFrom,transition,hpc,hs,rank_program_trace_return] using hNat r

theorem finish_prefix_naturals {n cap : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap→Bool)
    (s : MachineState rankProgram) (m M : ℕ) (hpc : s.pc=71) (hs : s.status=.running)
    (hm : s.naturals 3=m) (hz : s.naturals 10=0)
    (hM : 2 ≤ M) (hNat : ∀r,s.naturals r ≤ M) :
    ∀t,t ≤ 4 → ∀r,(runFrom rankProgram A tape s t).naturals r ≤ M := by
  by_cases hf : s.naturals 8=0 <;> by_cases hbad : m < s.naturals 9
  all_goals intro t ht
  all_goals interval_cases t <;> intro r
  all_goals simp [runFrom,transition,hpc,hs,rank_program_rank_return,hf,hbad,hz,hm,
    rank_program_return,Function.update_apply]
  all_goals (try split_ifs) <;> first | exact hNat _ | omega

#print axioms start_prefix_naturals
#print axioms bridge_prefix_naturals
#print axioms finish_prefix_naturals
end SchurFormal.TraceRankControllerVM
