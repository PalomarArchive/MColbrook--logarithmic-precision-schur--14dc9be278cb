module
public import Schur.LocalSplitPaddingRanks
public import Schur.LocalSplitPaddingScan
public import Schur.LocalSplitNaturalResources
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

inductive SplitPaddingControl where
  | commit | prepare | scan

@[expose] def paddingControlStart : SplitPaddingControl → Fin 6000
  | .commit=>3649 | .prepare=>3710 | .scan=>3760
@[expose] def paddingControlLength : SplitPaddingControl → ℕ
  | .commit=>6 | .prepare=>12 | .scan=>5

theorem split_padding_control_natural_reset {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState splitProgram) (phase : SplitPaddingControl) (b M : ℕ)
    (hpc : s.pc=paddingControlStart phase) (hs : s.status=.running) (hp : s.precision=some b)
    (hz : s.naturals 157=0) (hf : s.naturals 15=0) (hNat : ∀r,s.naturals r ≤ M) :
    ∀r,(runFrom splitProgram A tape s (paddingControlLength phase)).naturals r ≤ M := by
  intro r
  cases phase <;> simp only [paddingControlStart,paddingControlLength] at hpc ⊢
  all_goals
    simp [runFrom,transition,hpc,hs,hp,hz,hf,sampler_return,fillO_return,copyO_return,naturalOperation]
    simp only [Function.update_apply]
    split_ifs <;> first | exact hNat _ | omega

theorem split_padding_control_natural_bounds {n cap : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (tape : Fin cap → Bool)
    (s : MachineState splitProgram) (phase : SplitPaddingControl) (b M : ℕ)
    (hpc : s.pc=paddingControlStart phase) (hs : s.status=.running) (hp : s.precision=some b)
    (hz : s.naturals 157=0) (hf : s.naturals 15=0)
    (hLiteral : splitNativeLiteralBudget ≤ M) (hNat : ∀r,s.naturals r ≤ M) :
    (∀r,(runFrom splitProgram A tape s (paddingControlLength phase)).naturals r ≤ M) ∧
    (∀u,u ≤ paddingControlLength phase → ∀r,(runFrom splitProgram A tape s u).naturals r ≤ M^(2^64)) := by
  refine ⟨split_padding_control_natural_reset A tape s phase b M hpc hs hp hz hf hNat,?_⟩
  apply split_fixed_prefix A tape s M (paddingControlLength phase) hLiteral hNat
  cases phase <;> decide

end SchurFormal.LocalSplitVM
