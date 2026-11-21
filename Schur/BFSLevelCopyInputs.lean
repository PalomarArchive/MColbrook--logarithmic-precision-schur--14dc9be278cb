module
public import Schur.BFSLevelPhases
public import Schur.BlockExtractStorage
public import Schur.FrameStorage
public import Schur.CellStorage
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

theorem extractSetup_copy_inputs (k : LocalSplitKernel) (s : MachineState (levelProgram k))
    (hs : s.status=.running) :
    CopyVM.Inputs (projectState (copyEmbedding k).toRegisterEmbedding 0 (extractSetupAfter k s))
      (FrameStorage.blockExtractConfig (s.naturals 0) (s.naturals 5) (s.naturals 9) (s.naturals 14) (s.naturals 3)) := by
  constructor
  · exact hs
  · change (extractSetupAfter k s).naturals 35=s.naturals 5
    simp [extractSetupAfter,Function.update_apply,Fin.ext_iff]
  · change (extractSetupAfter k s).naturals 36=s.naturals 5
    simp [extractSetupAfter,Function.update_apply,Fin.ext_iff]
  · change (extractSetupAfter k s).naturals 37=s.naturals 9
    simp [extractSetupAfter,Function.update_apply,Fin.ext_iff]
  · change (extractSetupAfter k s).naturals 38=s.naturals 14
    simp [extractSetupAfter,Function.update_apply,Fin.ext_iff]
  · change (extractSetupAfter k s).naturals 39=s.naturals 0
    simp [extractSetupAfter,Function.update_apply,Fin.ext_iff]
  · change (extractSetupAfter k s).naturals 40=s.naturals 5
    simp [extractSetupAfter,Function.update_apply,Fin.ext_iff]
  · change (extractSetupAfter k s).naturals 41=s.naturals 3
    simp [extractSetupAfter,Function.update_apply,Fin.ext_iff]
  · change (extractSetupAfter k s).naturals 42=s.naturals 3
    simp [extractSetupAfter,Function.update_apply,Fin.ext_iff]
  · change (extractSetupAfter k s).naturals 43=0
    simp [extractSetupAfter,Function.update_apply,Fin.ext_iff]
  · change (extractSetupAfter k s).naturals 44=0
    simp [extractSetupAfter,Function.update_apply,Fin.ext_iff]

theorem frameSetup_copy_inputs (k : LocalSplitKernel) (s : MachineState (levelProgram k))
    (hs : s.status=.running) :
    CopyVM.Inputs (projectState (copyEmbedding k).toRegisterEmbedding 0 (frameSetupAfter k s))
      (FrameStorage.frameCopyConfig (s.naturals 0) (s.naturals 5) (s.naturals 15) (s.naturals 10) (s.naturals 3)) := by
  constructor
  · exact hs
  · change (frameSetupAfter k s).naturals 35=s.naturals 5
    simp [frameSetupAfter,Function.update_apply,Fin.ext_iff]
  · change (frameSetupAfter k s).naturals 36=s.naturals 5
    simp [frameSetupAfter,Function.update_apply,Fin.ext_iff]
  · change (frameSetupAfter k s).naturals 37=s.naturals 15
    simp [frameSetupAfter,Function.update_apply,Fin.ext_iff]
  · change (frameSetupAfter k s).naturals 38=s.naturals 10
    simp [frameSetupAfter,Function.update_apply,Fin.ext_iff]
  · change (frameSetupAfter k s).naturals 39=s.naturals 5
    simp [frameSetupAfter,Function.update_apply,Fin.ext_iff]
  · change (frameSetupAfter k s).naturals 40=s.naturals 0
    simp [frameSetupAfter,Function.update_apply,Fin.ext_iff]
  · change (frameSetupAfter k s).naturals 41=0
    simp [frameSetupAfter,Function.update_apply,Fin.ext_iff]
  · change (frameSetupAfter k s).naturals 42=0
    simp [frameSetupAfter,Function.update_apply,Fin.ext_iff]
  · change (frameSetupAfter k s).naturals 43=s.naturals 3
    simp [frameSetupAfter,Function.update_apply,Fin.ext_iff]
  · change (frameSetupAfter k s).naturals 44=s.naturals 3
    simp [frameSetupAfter,Function.update_apply,Fin.ext_iff]

theorem cellCopySetup_copy_inputs (k : LocalSplitKernel) (s : MachineState (levelProgram k))
    (hs : s.status=.running) :
    CopyVM.Inputs (projectState (copyEmbedding k).toRegisterEmbedding 0 (cellCopySetupAfter k s))
      (CellStorage.cellCopyConfig (s.naturals 13) (s.naturals 3) (s.naturals 3+s.naturals 6)) := by
  constructor
  · exact hs
  · change (cellCopySetupAfter k s).naturals 35=1
    simp [cellCopySetupAfter,Function.update_apply,Fin.ext_iff]
  · change (cellCopySetupAfter k s).naturals 36=2
    simp [cellCopySetupAfter,Function.update_apply,Fin.ext_iff]
  · change (cellCopySetupAfter k s).naturals 37=s.naturals 13+4*s.naturals 3
    simp [cellCopySetupAfter,Function.update_apply,Fin.ext_iff]
    ring
  · change (cellCopySetupAfter k s).naturals 38=s.naturals 13+4*(s.naturals 3+s.naturals 6)
    simp [cellCopySetupAfter,Function.update_apply,Fin.ext_iff]
    ring
  · change (cellCopySetupAfter k s).naturals 39=2
    simp [cellCopySetupAfter,Function.update_apply,Fin.ext_iff]
  · change (cellCopySetupAfter k s).naturals 40=2
    simp [cellCopySetupAfter,Function.update_apply,Fin.ext_iff]
  · change (cellCopySetupAfter k s).naturals 41=0
    simp [cellCopySetupAfter,Function.update_apply,Fin.ext_iff]
  · change (cellCopySetupAfter k s).naturals 42=0
    simp [cellCopySetupAfter,Function.update_apply,Fin.ext_iff]
  · change (cellCopySetupAfter k s).naturals 43=0
    simp [cellCopySetupAfter,Function.update_apply,Fin.ext_iff]
  · change (cellCopySetupAfter k s).naturals 44=0
    simp [cellCopySetupAfter,Function.update_apply,Fin.ext_iff]

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
