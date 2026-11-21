module
public import Schur.MainSamplerResources
public import Schur.BFSLevelNumericalCall
public section
namespace SchurFormal.MainVM
open Operational BFSLevelVM NativeControl NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem main_subdivision_literal_bounds (M:ℕ) (hLiteral:NativeLiteralBound mainProgram M):
    NativeLiteralBound actualSubdivisionProgram M ∧
    NativeLiteralBound actualLevelProgram M ∧ NativeLiteralBound LocalSplitVM.splitProgram M:=by
  let k:=actualLocalSplitKernel
  have subdivision:=subroutine_source_literal_bound mainEmbedding_9 (BFSRepeatVM.repeatLabel k 19 (by decide)) 30
    (BFSRepeatVM.repeat_code_19 k) (fun _ h=>h) M hLiteral
  have level:=subroutine_source_literal_bound (BFSRepeatVM.repeatEmbedding k) (controlLabel k 1199 (by decide)) 30
    (level_code_1199 k) (fun _ h=>h) M subdivision
  have split:=subroutine_source_literal_bound (numericalEmbedding k) k.returnLabel k.returnBase k.returnCode
    (fun _ h=>h) M level
  exact ⟨subdivision,level,split⟩

end SchurFormal.MainVM
