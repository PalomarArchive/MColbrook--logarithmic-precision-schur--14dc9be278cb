module
public import Schur.LocalSplitNewtonPrepare
public import Schur.LocalSplitNaturalResources
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.Operational
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false

theorem split_newton_prepare_natural_reset {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState splitProgram) (b:ℕ) (p:SplitData) (used M:ℕ)
    (hpc:s.pc=334) (h:SplitContext s b p used)
    (hNat:∀r,s.naturals r≤M) :
    ∀r,(runFrom splitProgram A tape s 12).naturals r≤M := by
  intro r
  simp [runFrom,transition,hpc,shift_return,h.status,h.precision,h.zero,naturalOperation,Function.update_apply]
  split_ifs <;> exact hNat _

theorem split_newton_prepare_natural_bounds {n cap:ℕ}
    (A:Matrix (Fin n) (Fin n) ℂ) (tape:Fin cap→Bool)
    (s:MachineState splitProgram) (b:ℕ) (p:SplitData) (used M:ℕ)
    (hpc:s.pc=334) (h:SplitContext s b p used) (res:SplitNaturalResources p M)
    (hNat:∀r,s.naturals r≤M) :
    (∀r,(runFrom splitProgram A tape s 12).naturals r≤M) ∧
    ∀u,u≤12→∀r,(runFrom splitProgram A tape s u).naturals r≤M^(2^64) :=
  ⟨split_newton_prepare_natural_reset A tape s b p used M hpc h hNat,
    split_fixed_prefix A tape s M 12 res.literals hNat (by decide)⟩

#print axioms split_newton_prepare_natural_reset
#print axioms split_newton_prepare_natural_bounds
end SchurFormal.LocalSplitVM
