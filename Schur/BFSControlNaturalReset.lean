module
public import Schur.BFSLevelPhases
public import Schur.BFSLevelBranches
public import Schur.MachineNaturalBounds
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem extract_setup_natural_reset (k : LocalSplitKernel) (s : MachineState (levelProgram k))
    (M : ℕ) (hNat : ∀r,s.naturals r≤M) : ∀r,(extractSetupAfter k s).naturals r≤M := by
  intro r
  simp only [extractSetupAfter,Function.update_apply]
  split_ifs <;> first | exact hNat _ | omega

theorem frame_setup_natural_reset (k : LocalSplitKernel) (s : MachineState (levelProgram k))
    (M : ℕ) (hM : 1≤M) (hNat : ∀r,s.naturals r≤M) : ∀r,(frameSetupAfter k s).naturals r≤M := by
  intro r
  simp only [frameSetupAfter,Function.update_apply]
  split_ifs <;> first | exact hNat _ | omega

theorem identity_fill_setup_natural_reset (k : LocalSplitKernel) (s : MachineState (levelProgram k))
    (M : ℕ) (hNat : ∀r,s.naturals r≤M) (hCount : 2*s.naturals 5*s.naturals 5≤M) :
    ∀r,(identityFillSetupAfter k s).naturals r≤M := by
  have square : s.naturals 5*s.naturals 5≤M := by nlinarith
  intro r
  simp only [identityFillSetupAfter,Function.update_apply]
  split_ifs <;> first | exact hNat _ | nlinarith

theorem identity_diagonal_setup_natural_reset (k : LocalSplitKernel) (s : MachineState (levelProgram k))
    (M : ℕ) (hNat : ∀r,s.naturals r≤M) (hStride : 2*(s.naturals 5+1)≤M) :
    ∀r,(identityDiagonalSetupAfter k s).naturals r≤M := by
  intro r
  simp only [identityDiagonalSetupAfter,Function.update_apply]
  split_ifs <;> first | exact hNat _ | nlinarith

theorem first_cut_setup_natural_reset (k : LocalSplitKernel) (s : MachineState (levelProgram k))
    (M : ℕ) (hM : 1≤M) (hNat : ∀r,s.naturals r≤M) :
    ∀r,(firstCutSetupAfter k s).naturals r≤M := by
  intro r
  simp only [firstCutSetupAfter,Function.update_apply]
  split_ifs <;> first | exact hNat _ | omega

theorem second_cut_setup_natural_reset (k : LocalSplitKernel) (s : MachineState (levelProgram k))
    (M : ℕ) (hM : 2≤M) (hNat : ∀r,s.naturals r≤M) (hLeader : s.naturals 3+s.naturals 6≤M) :
    ∀r,(secondCutSetupAfter k s).naturals r≤M := by
  intro r
  simp only [secondCutSetupAfter,Function.update_apply]
  split_ifs <;> first | exact hNat _ | omega

theorem marker_setup_natural_reset (k : LocalSplitKernel) (s : MachineState (levelProgram k))
    (M : ℕ) (hNat : ∀r,s.naturals r≤M) : ∀r,(markerSetupAfter k s).naturals r≤M := by
  intro r
  simp only [markerSetupAfter,Function.update_apply]
  split_ifs <;> exact hNat _

theorem increment_count_natural_reset (k : LocalSplitKernel) (s : MachineState (levelProgram k))
    (M : ℕ) (hNat : ∀r,s.naturals r≤M) (hCount : s.naturals 8+1≤M) :
    ∀r,(incrementCountAfter k s).naturals r≤M := by
  intro r
  simp only [incrementCountAfter,Function.update_apply]
  split_ifs <;> first | exact hNat _ | exact hCount

theorem advance_natural_reset (k : LocalSplitKernel) (s : MachineState (levelProgram k))
    (M : ℕ) (hNat : ∀r,s.naturals r≤M) : ∀r,(advanceAfter k s).naturals r≤M := by
  intro r
  simp only [advanceAfter,Function.update_apply]
  split_ifs <;> exact hNat _

theorem trivial_cut_natural_reset (k : LocalSplitKernel) (s : MachineState (levelProgram k))
    (M lower : ℕ) (hNat : ∀r,s.naturals r≤M) (hLower : lower≤M) :
    ∀r,(trivialCutAfter k s lower).naturals r≤M := by
  intro r
  simp only [trivialCutAfter,Function.update_apply]
  split_ifs <;> first | exact hNat _ | omega

theorem numerical_decode_natural_reset (k : LocalSplitKernel) (s : MachineState (levelProgram k))
    (M : ℕ) (hNat : ∀r,s.naturals r≤M) : ∀r,(numericalDecodeAfter k s).naturals r≤M := by
  intro r
  simp only [numericalDecodeAfter,Function.update_apply]
  split_ifs <;> exact hNat _

theorem boundary_decode_natural_reset (k : LocalSplitKernel) (s : MachineState (levelProgram k))
    (M : ℕ) (hNat : ∀r,s.naturals r≤M) : ∀r,(boundaryDecodeAfter k s).naturals r≤M := by
  have hsub : s.naturals 40-s.naturals 3≤M := (Nat.sub_le _ _).trans (hNat 40)
  intro r
  simp only [boundaryDecodeAfter,Function.update_apply]
  split_ifs <;> first | exact hNat _ | exact hsub

theorem sweep_fixed_prefix_naturals {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (M steps : ℕ)
    (hM : 2≤M) (literal : NativeLiteralBound (levelProgram k) M)
    (hNat : ∀r,s.naturals r≤M) (hSteps : steps≤64) :
    ∀u,u≤steps → ∀r,(runFrom (levelProgram k) A tape s u).naturals r≤M^(2^64) := by
  intro u hu r
  exact runFrom_prefix_naturals_bound A tape s M 64 hM literal hNat u (hu.trans hSteps) r

#print axioms extract_setup_natural_reset
#print axioms frame_setup_natural_reset
#print axioms identity_fill_setup_natural_reset
#print axioms identity_diagonal_setup_natural_reset
#print axioms first_cut_setup_natural_reset
#print axioms second_cut_setup_natural_reset
#print axioms marker_setup_natural_reset
#print axioms increment_count_natural_reset
#print axioms advance_natural_reset
#print axioms trivial_cut_natural_reset
#print axioms numerical_decode_natural_reset
#print axioms boundary_decode_natural_reset
#print axioms sweep_fixed_prefix_naturals
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
