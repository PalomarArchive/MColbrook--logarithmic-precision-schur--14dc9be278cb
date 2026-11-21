module
public import Schur.LocalSplitRankControl
public import Schur.LocalSplitNaturalResources
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 65536

theorem split_trivial_rank_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState splitProgram) (b : ℕ) (p : SplitData) (used r M : ℕ)
    (hpc : s.pc=122) (ctx : SplitThresholdContext s b p used) (hr : s.naturals 132=r)
    (htrivial : r=0 ∨ r=p.m) (hM : 1 ≤ M) (hNat : ∀j,s.naturals j ≤ M) :
    ∀u,u ≤ 3 → ∀j,(runFrom splitProgram A tape s u).naturals j ≤ M := by
  intro u hu j
  by_cases zero : r=0
  · interval_cases u
    all_goals simp [runFrom,transition,hpc,ctx.status,ctx.zero,ctx.order,hr,zero,Function.update_apply,split_program_return]
    all_goals first | exact hNat _ | (split_ifs <;> first | exact hM | exact hNat _)
  · have full : r=p.m:=htrivial.resolve_left zero
    have nonzero : p.m≠0:=by rw [←full];exact zero
    interval_cases u
    all_goals simp [runFrom,transition,hpc,ctx.status,ctx.zero,ctx.order,hr,zero,full,nonzero,Function.update_apply,split_program_return]
    all_goals first | exact hNat _ | (split_ifs <;> first | exact hM | exact hNat _)

end SchurFormal.LocalSplitVM
