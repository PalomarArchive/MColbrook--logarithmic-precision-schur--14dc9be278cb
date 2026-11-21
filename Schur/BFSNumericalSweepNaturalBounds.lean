module
public import Schur.BFSSweepContinuationResources
public import Schur.BFSNumericalContinuationNaturalBounds
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem numerical_sweep_continuation_natural_bounds {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k))
    (p : Controls) (d : SweepData) (horizontal : Bool)
    (ctx : SweepContext k s p d horizontal)
    (hpc : s.pc=controlLabel k 74 (by decide))
    (M : ℕ) (res : SweepNaturalResources p d M)
    (bound : s.naturals 3+s.naturals 5≤d.n) (count : s.naturals 8≤d.n)
    (hNat : ∀r,s.naturals r≤M) (literal : NativeLiteralBound (levelProgram k) M) :
    let T:=numericalContinuationSteps (s.naturals 5) (s.naturals 196) (s.naturals 197) (s.naturals 198)
    (∀r,(runFrom (levelProgram k) A tape s T).naturals r≤M) ∧
    (∀u,u≤T → ∀r,(runFrom (levelProgram k) A tape s u).naturals r≤M^(2^128)) := by
  obtain ⟨order,frame,cells,markers,countBound,square,stride,localEnd⟩:=
    sweep_continuation_resources k s p d horizontal ctx M res bound count
  exact numerical_continuation_natural_bounds k A tape s horizontal hpc ctx.status
    ctx.horizontal ctx.zero ctx.one ctx.two M (SweepNaturalResources.four p d M res) hNat
    order frame cells markers countBound square stride localEnd literal

#print axioms numerical_sweep_continuation_natural_bounds
end SchurFormal.BFSLevelVM
