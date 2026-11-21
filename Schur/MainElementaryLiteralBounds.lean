module
public import Schur.MainConstantPrepBounds
public section
namespace SchurFormal.MainVM
open Operational NativeControl.Compiler SamplerEntryVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

theorem main_elementary_literal_bounds (M:ℕ) (hLiteral:NativeLiteralBound mainProgram M):
    NativeLiteralBound constantPrepProgram M ∧
      NativeLiteralBound SamplerLogVM.logProgram M ∧
      NativeLiteralBound SamplerAtanVM.atanProgram M:=by
  have prep:=subroutine_source_literal_bound mainEmbedding_4 410 0
    (entry_control_code _ 410 (by decide)) (fun _ h=>h) M hLiteral
  refine ⟨prep,?_,?_⟩
  · exact subroutine_source_literal_bound (entryLogVEmbedding constantPrepFallback) 26 0
      (SamplerLogVM.log_code_outside 26 (Or.inr (by decide))) (fun _ h=>h) M prep
  · exact subroutine_source_literal_bound (entryAtanFiveEmbedding constantPrepFallback) 26 0
      (SamplerAtanVM.atan_code_outside 26 (Or.inr (by decide))) (fun _ h=>h) M prep

end SchurFormal.MainVM
