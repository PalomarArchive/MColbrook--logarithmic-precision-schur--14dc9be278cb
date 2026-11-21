module
public import Schur.LocalSplitPaddingControlBounds
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

theorem split_padding_noncommit_natural_reset {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState splitProgram) (phase : SplitPaddingControl) (M : ℕ)
    (hphase : phase≠.commit) (hpc : s.pc=paddingControlStart phase) (hs : s.status=.running)
    (hz : s.naturals 157=0) (hNat : ∀r,s.naturals r ≤ M) :
    ∀r,(runFrom splitProgram A tape s (paddingControlLength phase)).naturals r ≤ M := by
  intro r
  cases phase <;> simp only [paddingControlStart,paddingControlLength] at hpc ⊢
  · exact False.elim (hphase rfl)
  all_goals
    simp [runFrom,transition,hpc,hs,hz,fillO_return,copyO_return,naturalOperation]
    simp only [Function.update_apply]
    split_ifs <;> first | exact hNat _ | omega

theorem split_padding_noncommit_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState splitProgram) (phase : SplitPaddingControl) (M : ℕ)
    (hphase : phase≠.commit) (hpc : s.pc=paddingControlStart phase) (hs : s.status=.running)
    (hz : s.naturals 157=0)
    (hLiteral : splitNativeLiteralBudget ≤ M) (hNat : ∀r,s.naturals r ≤ M) :
    (∀r,(runFrom splitProgram A tape s (paddingControlLength phase)).naturals r ≤ M) ∧
    (∀u,u ≤ paddingControlLength phase → ∀r,(runFrom splitProgram A tape s u).naturals r ≤ M^(2^64)) := by
  refine ⟨split_padding_noncommit_natural_reset A tape s phase M hphase hpc hs hz hNat,?_⟩
  apply split_fixed_prefix A tape s M (paddingControlLength phase) hLiteral hNat
  cases phase <;> decide

end SchurFormal.LocalSplitVM
