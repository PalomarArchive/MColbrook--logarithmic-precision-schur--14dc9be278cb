module
public import Schur.BFSLevelSuffixKernel
public import Schur.MachineNaturalBounds
public import Schur.QRLinkedLiteralBounds
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

structure SuffixNaturalResources (p : SuffixData) (M : ℕ) : Prop where
  two : 2≤M
  buffers : ∀i,suffixBase p i+2*p.n*p.n+1≤M
  markers : p.markers+p.n+1≤M
  scratch : p.scratch+1≤M

theorem suffix_setup_natural_reset (k : LocalSplitKernel) (phase : SuffixSetup)
    (s : MachineState (levelProgram k)) (n M : ℕ) (hn : s.naturals 0=n)
    (hNat : ∀r,s.naturals r≤M) (hcount : 2*n*n≤M) :
    ∀r,(suffixSetupAfter k phase s).naturals r≤M := by
  have square : s.naturals 0*s.naturals 0≤M:=by rw [hn];nlinarith
  have twice : s.naturals 0*s.naturals 0*2≤M:=by rw [hn];nlinarith
  cases phase <;> (try (rename_i site;cases site))
  all_goals intro r
  all_goals simp only [suffixSetupAfter,guardYSetupAfter,guardQSetupAfter,guardLeftSetupAfter,guardRawSetupAfter,
    multiplyQSetupAfter,multiplyLeftSetupAfter,multiplyRawSetupAfter,adjointSetupAfter,maskSetupAfter,Function.update_apply]
  all_goals split_ifs <;> first | exact twice | exact square | exact hNat _

theorem suffix_swap_natural_reset (k : LocalSplitKernel) (s : MachineState (levelProgram k)) (M : ℕ)
    (hNat : ∀r,s.naturals r≤M) : ∀r,(swapOutputsAfter k s).naturals r≤M := by
  intro r
  simp only [swapOutputsAfter,Function.update_apply]
  split_ifs <;>exact hNat _

theorem suffix_exception_natural_reset (k : LocalSplitKernel) (s : MachineState (levelProgram k)) (M : ℕ)
    (hM : 1≤M) (hNat : ∀r,s.naturals r≤M) : ∀r,(exceptionFlagAfter k s).naturals r≤M := by
  intro r
  simp only [exceptionFlagAfter,Function.update_apply]
  split_ifs <;> first | exact hM | exact hNat _

theorem suffix_control_prefix_naturals {inputOrder cap : ℕ}
    (k : LocalSplitKernel)
    (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ) (tape : Fin cap → Bool)
    (s : MachineState (levelProgram k)) (M : ℕ) (hM : 2≤M)
    (literal : NativeLiteralBound (levelProgram k) M) (hNat : ∀r,s.naturals r≤M) :
    ∀t,t≤16 → ∀r,(runFrom (levelProgram k) A tape s t).naturals r≤M^(2^24) := by
  intro t ht r
  exact (runFrom_prefix_naturals_bound A tape s M 16 hM literal hNat t ht r).trans
    (Nat.pow_le_pow_right (by omega) (by decide))

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
