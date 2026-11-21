module
public import Schur.BFSLevelPhases
public import Schur.BFSLevelBranches
public import Schur.BFSLevelInitialization
public import Schur.SubroutineFrame
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

@[expose] def CounterFrame (k : LocalSplitKernel) (s t : MachineState (levelProgram k)) : Prop :=
  t.naturals 58=s.naturals 58 ∧ t.naturals 59=s.naturals 59

theorem CounterFrame_refl (k : LocalSplitKernel) (s : MachineState (levelProgram k)) : CounterFrame k s s := ⟨rfl,rfl⟩

theorem CounterFrame_trans (k : LocalSplitKernel) (s t u : MachineState (levelProgram k))
    (hst : CounterFrame k s t) (htu : CounterFrame k t u) : CounterFrame k s u :=
  ⟨htu.1.trans hst.1,htu.2.trans hst.2⟩

theorem entrySetup_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (entrySetupAfter k s) := by
  constructor <;> simp [entrySetupAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem start_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (startAfter k s) := by
  constructor <;> simp [startAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem boundarySetup_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (boundarySetupAfter k s) := by
  constructor <;> simp [boundarySetupAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem scalarFrame_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (scalarFrameAfter k s) := by
  constructor <;> simp [scalarFrameAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem advance_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (advanceAfter k s) := by
  constructor <;> simp [advanceAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem extractSetup_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (extractSetupAfter k s) := by
  constructor <;> simp [extractSetupAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem cellLoad_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (cellLoadAfter k s) := by
  constructor <;> simp [cellLoadAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem numericalSetup_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (numericalSetupAfter k s) := by
  constructor <;> simp [numericalSetupAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem identityFillSetup_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (identityFillSetupAfter k s) := by
  constructor <;> simp [identityFillSetupAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem identityDiagonalSetup_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (identityDiagonalSetupAfter k s) := by
  constructor <;> simp [identityDiagonalSetupAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem frameSetup_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (frameSetupAfter k s) := by
  constructor <;> simp [frameSetupAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem cellCopySetup_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (cellCopySetupAfter k s) := by
  constructor <;> simp [cellCopySetupAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem firstCutSetup_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (firstCutSetupAfter k s) := by
  constructor <;> simp [firstCutSetupAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem endpointSetup_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (endpointSetupAfter k s) := by
  constructor <;> simp [endpointSetupAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem secondCutSetup_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (secondCutSetupAfter k s) := by
  constructor <;> simp [secondCutSetupAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem markerSetup_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (markerSetupAfter k s) := by
  constructor <;> simp [markerSetupAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem incrementCount_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (incrementCountAfter k s) := by
  constructor <;> simp [incrementCountAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem guardYSetup_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (guardYSetupAfter k s) := by
  constructor <;> simp [guardYSetupAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem multiplyQSetup_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (multiplyQSetupAfter k s) := by
  constructor <;> simp [multiplyQSetupAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem guardQSetup_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (guardQSetupAfter k s) := by
  constructor <;> simp [guardQSetupAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem adjointSetup_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (adjointSetupAfter k s) := by
  constructor <;> simp [adjointSetupAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem multiplyLeftSetup_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (multiplyLeftSetupAfter k s) := by
  constructor <;> simp [multiplyLeftSetupAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem guardLeftSetup_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (guardLeftSetupAfter k s) := by
  constructor <;> simp [guardLeftSetupAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem multiplyRawSetup_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (multiplyRawSetupAfter k s) := by
  constructor <;> simp [multiplyRawSetupAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem guardRawSetup_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (guardRawSetupAfter k s) := by
  constructor <;> simp [guardRawSetupAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem maskSetup_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (maskSetupAfter k s) := by
  constructor <;> simp [maskSetupAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem swapOutputs_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (swapOutputsAfter k s) := by
  constructor <;> simp [swapOutputsAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem exceptionFlag_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (exceptionFlagAfter k s) := by
  constructor <;> simp [exceptionFlagAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem loopTest_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (loopTestAfter k s) := by
  constructor <;> simp [loopTestAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem boundaryDecode_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (boundaryDecodeAfter k s) := by
  constructor <;> simp [boundaryDecodeAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem numericalDecode_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) :
    CounterFrame k s (numericalDecodeAfter k s) := by
  constructor <;> simp [numericalDecodeAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

theorem trivialCut_counter_frame (k : LocalSplitKernel) (s : MachineState (levelProgram k)) (lower : ℕ) :
    CounterFrame k s (trivialCutAfter k s lower) := by
  constructor <;> simp [trivialCutAfter,CounterFrame,Function.update_apply,Fin.ext_iff]

/-- Every actual embedded call preserves the outer level and depth counters. -/
theorem linked_call_counter_frame {P : Program} (k : LocalSplitKernel)
    (e : SubroutineEmbedding P (levelProgram k))
    (ret : Fin (P.extraLabels+1)) (base : Fin (P.extraNaturals+3))
    (hcode : P.code ret=.halt base) (hactive : ∀pc,pc≠ret→e.active pc)
    (hbank : ∀i,(e.naturals i).val<58 ∨ 64≤(e.naturals i).val)
    {inputOrder cap : ℕ} (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (T : ℕ)
    (hpc : s.pc=e.labels 0)
    (hstatus : (runFrom P A tape (projectState e.toRegisterEmbedding 0 s) T).status=.running) :
    CounterFrame k s (runFrom (levelProgram k) A tape s T) := by
  let u := projectState e.toRegisterEmbedding 0 s
  have hrel := projectState_relation e.toRegisterEmbedding 0 s hpc
  have hpref := runFrom_prefix_avoids_halt A tape u T hstatus ret base hcode
  have hbefore : ∀j,j<T→e.active (runFrom P A tape u j).pc := fun j hj=>hactive _ (hpref j hj)
  constructor
  · exact subroutine_natural_frame e A tape u s hrel T hbefore 58 (by
      intro i heq
      have hv := congrArg Fin.val heq
      change (e.naturals i).val=58 at hv
      rcases hbank i with h|h <;> omega)
  · exact subroutine_natural_frame e A tape u s hrel T hbefore 59 (by
      intro i heq
      have hv := congrArg Fin.val heq
      change (e.naturals i).val=59 at hv
      rcases hbank i with h|h <;> omega)

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
