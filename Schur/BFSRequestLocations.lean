module
public import Schur.BFSActualPrograms
public section
namespace SchurFormal.BFSLevelVM
set_option autoImplicit false

theorem actual_level_request_location :
    ((numericalEmbedding actualLocalSplitKernel).labels 3219).val=4419 := rfl

theorem actual_repeat_request_location :
    (BFSRepeatVM.repeatEmbedding actualLocalSplitKernel).labels
      ((numericalEmbedding actualLocalSplitKernel).labels 3219)=
      (4439 : Fin (actualSubdivisionProgram.extraLabels+1)) := by
  apply Fin.ext
  rfl

end SchurFormal.BFSLevelVM
