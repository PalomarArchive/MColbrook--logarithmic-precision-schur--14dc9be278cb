module
public import Schur.BFSRepeatProgram
public import Schur.LocalSplitProgram
public section
namespace SchurFormal.BFSLevelVM

/-- The BFS controller calls the actual finite local-split instruction program. -/
@[expose] def actualLocalSplitKernel : LocalSplitKernel where
  program := LocalSplitVM.splitProgram
  realRegisters := rfl
  naturalRegisters := rfl
  returnLabel := 5999
  returnBase := 0
  returnCode := LocalSplitVM.split_program_return

@[expose] def actualLevelProgram : Program := levelProgram actualLocalSplitKernel

@[expose] def actualSubdivisionProgram : Program := BFSRepeatVM.repeatProgram actualLocalSplitKernel

theorem actual_program_shapes :
    actualLevelProgram.realRegisters=224 ∧ actualLevelProgram.extraNaturals+3=256 ∧
    actualSubdivisionProgram.realRegisters=224 ∧ actualSubdivisionProgram.extraNaturals+3=256 :=
  ⟨rfl,rfl,rfl,rfl⟩

end SchurFormal.BFSLevelVM
