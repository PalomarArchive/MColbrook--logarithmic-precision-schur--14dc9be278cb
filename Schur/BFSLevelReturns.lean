module
public import Schur.BFSLevelControls
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 65536

@[simp] theorem level_initialization_return (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 290 (by decide))=.jump (controlLabel k 11 (by decide)) := by
  have h := level_return_code k [] [boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (initializationBlock k) rfl
  exact h.trans (congrArg Instruction.jump (controlLabel_ofNat k 11 (by decide)))

@[simp] theorem level_boundary_return (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 315 (by decide))=.jump (controlLabel k 16 (by decide)) := by
  have h := level_return_code k [initializationBlock k] [copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (boundaryBlock k) rfl
  exact h.trans (congrArg Instruction.jump (controlLabel_ofNat k 16 (by decide)))

@[simp] theorem level_copy_return (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 370 (by decide))=.jump (controlLabel k 190 (by decide)) := by
  have h := level_return_code k [initializationBlock k,boundaryBlock k] [midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (copyBlock k) rfl
  exact h.trans (congrArg Instruction.jump (controlLabel_ofNat k 190 (by decide)))

@[simp] theorem level_midpoint_return (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 386 (by decide))=.jump (controlLabel k 53 (by decide)) := by
  have h := level_return_code k [initializationBlock k,boundaryBlock k,copyBlock k] [endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (midpointBlock k) rfl
  exact h.trans (congrArg Instruction.jump (controlLabel_ofNat k 53 (by decide)))

@[simp] theorem level_endpoint_return (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 415 (by decide))=.jump (controlLabel k 143 (by decide)) := by
  have h := level_return_code k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k] [markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (endpointBlock k) rfl
  exact h.trans (congrArg Instruction.jump (controlLabel_ofNat k 143 (by decide)))

@[simp] theorem level_marker_return (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 433 (by decide))=.jump (controlLabel k 151 (by decide)) := by
  have h := level_return_code k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k] [identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (markerBlock k) rfl
  exact h.trans (congrArg Instruction.jump (controlLabel_ofNat k 151 (by decide)))

@[simp] theorem level_identityFill_return (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 450 (by decide))=.jump (controlLabel k 83 (by decide)) := by
  have h := level_return_code k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k] [identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (identityFillBlock k) rfl
  exact h.trans (congrArg Instruction.jump (controlLabel_ofNat k 83 (by decide)))

@[simp] theorem level_identityDiagonal_return (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 470 (by decide))=.jump (controlLabel k 90 (by decide)) := by
  have h := level_return_code k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k] [maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (identityDiagonalBlock k) rfl
  exact h.trans (congrArg Instruction.jump (controlLabel_ofNat k 90 (by decide)))

@[simp] theorem level_mask_return (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 530 (by decide))=.jump (controlLabel k 1158 (by decide)) := by
  have h := level_return_code k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k] [adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (maskBlock k) rfl
  exact h.trans (congrArg Instruction.jump (controlLabel_ofNat k 1158 (by decide)))

@[simp] theorem level_adjoint_return (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 580 (by decide))=.jump (controlLabel k 1127 (by decide)) := by
  have h := level_return_code k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k] [guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (adjointBlock k) rfl
  exact h.trans (congrArg Instruction.jump (controlLabel_ofNat k 1127 (by decide)))

@[simp] theorem level_guardY_return (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 712 (by decide))=.jump (controlLabel k 1109 (by decide)) := by
  have h := level_return_code k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k] [guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (guardYBlock k) rfl
  exact h.trans (congrArg Instruction.jump (controlLabel_ofNat k 1109 (by decide)))

@[simp] theorem level_guardQ_return (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 732 (by decide))=.jump (controlLabel k 1123 (by decide)) := by
  have h := level_return_code k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k] [guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (guardQBlock k) rfl
  exact h.trans (congrArg Instruction.jump (controlLabel_ofNat k 1123 (by decide)))

@[simp] theorem level_guardLeft_return (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 752 (by decide))=.jump (controlLabel k 1140 (by decide)) := by
  have h := level_return_code k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k] [guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (guardLeftBlock k) rfl
  exact h.trans (congrArg Instruction.jump (controlLabel_ofNat k 1140 (by decide)))

@[simp] theorem level_guardRaw_return (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 772 (by decide))=.jump (controlLabel k 1154 (by decide)) := by
  have h := level_return_code k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k] [multiplyQBlock k,multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (guardRawBlock k) rfl
  exact h.trans (congrArg Instruction.jump (controlLabel_ofNat k 1154 (by decide)))

@[simp] theorem level_multiplyQ_return (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 880 (by decide))=.jump (controlLabel k 1114 (by decide)) := by
  have h := level_return_code k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k] [multiplyLeftBlock k,multiplyRawBlock k,numericalBlock k] (multiplyQBlock k) rfl
  exact h.trans (congrArg Instruction.jump (controlLabel_ofNat k 1114 (by decide)))

@[simp] theorem level_multiplyLeft_return (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 980 (by decide))=.jump (controlLabel k 1131 (by decide)) := by
  have h := level_return_code k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k] [multiplyRawBlock k,numericalBlock k] (multiplyLeftBlock k) rfl
  exact h.trans (congrArg Instruction.jump (controlLabel_ofNat k 1131 (by decide)))

@[simp] theorem level_multiplyRaw_return (k : LocalSplitKernel) :
    (levelProgram k).code (controlLabel k 1080 (by decide))=.jump (controlLabel k 1145 (by decide)) := by
  have h := level_return_code k [initializationBlock k,boundaryBlock k,copyBlock k,midpointBlock k,endpointBlock k,markerBlock k,identityFillBlock k,identityDiagonalBlock k,maskBlock k,adjointBlock k,guardYBlock k,guardQBlock k,guardLeftBlock k,guardRawBlock k,multiplyQBlock k,multiplyLeftBlock k] [numericalBlock k] (multiplyRawBlock k) rfl
  exact h.trans (congrArg Instruction.jump (controlLabel_ofNat k 1145 (by decide)))

end SchurFormal.BFSLevelVM
