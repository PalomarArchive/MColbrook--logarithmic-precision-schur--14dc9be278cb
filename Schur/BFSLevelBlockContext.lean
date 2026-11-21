module
public import Schur.BFSLevelCounterFrame
public section
namespace SchurFormal.BFSLevelVM
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

@[expose] def BlockCoreRegister (r : ℕ) : Prop :=
  r<24 ∨ r=29 ∨ r=30 ∨ r=31 ∨ (52≤r ∧ r<64)

@[expose] def BlockCoreFrame (k : LocalSplitKernel) (s t : MachineState (levelProgram k)) : Prop :=
  ∀r : Fin ((levelProgram k).extraNaturals+3),BlockCoreRegister r.val → t.naturals r=s.naturals r

theorem BlockCoreFrame_trans (k : LocalSplitKernel) (s t u : MachineState (levelProgram k))
    (hst : BlockCoreFrame k s t) (htu : BlockCoreFrame k t u) : BlockCoreFrame k s u :=
  fun r hr=>(htu r hr).trans (hst r hr)

theorem blockCoreFrame_of_call (k : LocalSplitKernel) (s t : MachineState (levelProgram k))
    (h : ∀r : Fin ((levelProgram k).extraNaturals+3),r.val<32 ∨ 43≤r.val → t.naturals r=s.naturals r) :
    BlockCoreFrame k s t := by
  intro r hr
  apply h r
  dsimp [BlockCoreRegister] at hr
  omega

theorem firstCutSetup_block_core (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    BlockCoreFrame k s (firstCutSetupAfter k s) := by
  intro r hr
  simp [firstCutSetupAfter,Function.update_apply,Fin.ext_iff]
  dsimp [BlockCoreRegister] at hr
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

theorem secondCutSetup_block_core (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    BlockCoreFrame k s (secondCutSetupAfter k s) := by
  intro r hr
  simp [secondCutSetupAfter,Function.update_apply,Fin.ext_iff]
  dsimp [BlockCoreRegister] at hr
  split_ifs <;> simp_all [Fin.ext_iff] <;> omega

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
