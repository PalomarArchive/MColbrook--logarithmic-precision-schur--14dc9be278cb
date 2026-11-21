module
public import Schur.LocalSplitLateFrame
public import Schur.LocalSplitLateControl
public import Schur.LocalSplitNaturalResources
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 65536

theorem split_late_control_natural_reset {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState splitProgram) (phase : SplitLatePhase) (M : ℕ)
    (hpc : s.pc=lateStart phase) (hs : s.status=.running)
    (hz : s.naturals 157=0) (hf : s.naturals (lateFlag phase)=0)
    (hNat : ∀r,s.naturals r ≤ M) :
    ∀r,(runFrom splitProgram A tape s (lateLength phase)).naturals r ≤ M := by
  intro r
  cases phase <;> simp only [lateStart,lateLength,lateFlag] at hpc hf ⊢
  all_goals
    simp [runFrom,transition,hpc,hs,hz,hf,scanO_return,multiply_return,scanA_return,
      factor_return,scanU_return,scanR_return,naturalOperation]
    simp only [Function.update_apply]
    split_ifs <;> exact hNat _

theorem split_late_control_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState splitProgram) (phase : SplitLatePhase) (M : ℕ)
    (hpc : s.pc=lateStart phase) (hs : s.status=.running)
    (hz : s.naturals 157=0) (hf : s.naturals (lateFlag phase)=0)
    (hLiteral : splitNativeLiteralBudget ≤ M) (hNat : ∀r,s.naturals r ≤ M) :
    (∀r,(runFrom splitProgram A tape s (lateLength phase)).naturals r ≤ M) ∧
    (∀u,u ≤ lateLength phase → ∀r,(runFrom splitProgram A tape s u).naturals r ≤ M^(2^64)) := by
  refine ⟨split_late_control_natural_reset A tape s phase M hpc hs hz hf hNat,?_⟩
  apply split_fixed_prefix A tape s M (lateLength phase) hLiteral hNat
  cases phase <;> decide

theorem split_reject_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState splitProgram) (phase : SplitGuardPhase) (M : ℕ)
    (hpc : s.pc=splitGuardReturn phase) (hs : s.status=.running)
    (hz : s.naturals 157=0) (hf : s.naturals (splitGuardFlag phase)≠0)
    (hLiteral : splitNativeLiteralBudget ≤ M) (hNat : ∀r,s.naturals r ≤ M) :
    (∀r,(runFrom splitProgram A tape s 3).naturals r ≤ M) ∧
    (∀u,u ≤ 3 → ∀r,(runFrom splitProgram A tape s u).naturals r ≤ M^(2^64)) := by
  refine ⟨?_,split_fixed_prefix A tape s M 3 hLiteral hNat (by decide)⟩
  rw [split_guard_rejected_steps A tape s phase hpc hs hz hf]
  have hM : 1 ≤ M:=by dsimp [splitNativeLiteralBudget] at hLiteral;omega
  intro r
  simp only [splitRejected,Function.update_apply]
  split_ifs
  · exact hM
  · exact hNat r

end SchurFormal.LocalSplitVM
