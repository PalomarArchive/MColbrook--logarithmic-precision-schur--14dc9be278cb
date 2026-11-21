module
public import Schur.MainFormationAllPaths
public import Schur.MainElementaryLiteralBounds
public section
namespace SchurFormal.MainVM
open Operational NativeControl NativeControl.Compiler NativeSchedule NativeSchedule.Circuit ExplicitSchedule ControlGrowth
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

theorem main_sampler_literal_bounds (M:ℕ) (hLiteral:NativeLiteralBound mainProgram M):
    NativeLiteralBound SamplerMatrixVM.matrixProgram M ∧
      NativeLiteralBound SamplerEntryVM.cachedEntryProgram M ∧
      NativeLiteralBound SamplerWordPairVM.pairProgram M ∧
      NativeLiteralBound SamplerBinadeVM.binadeProgram M ∧
      NativeLiteralBound SamplerLogVM.logProgram M:=by
  have formation:=subroutine_source_literal_bound mainEmbedding_6 900 0
    InitialFormationVM.formation_code_900 (fun _ h=>h) M hLiteral
  have matrix:=subroutine_source_literal_bound InitialFormationVM.formationSampleEmbedding 449 0
    SamplerMatrixVM.matrix_program_return (fun _ h=>h) M formation
  have entry:=subroutine_source_literal_bound SamplerMatrixVM.matrixEntryEmbedding 410 0
    (SamplerEntryVM.entry_control_code SamplerEntryVM.cachedEntryFallback 410 (by decide))
    (fun _ h=>h) M matrix
  refine ⟨matrix,entry,?_,?_,?_⟩
  · exact subroutine_source_literal_bound (SamplerEntryVM.entryWordsEmbedding SamplerEntryVM.cachedEntryFallback) 39 0
      (SamplerWordPairVM.pair_code_outside 39 (Or.inr (Or.inr (by decide)))) (fun _ h=>h) M entry
  · exact subroutine_source_literal_bound (SamplerEntryVM.entryBinadeEmbedding SamplerEntryVM.cachedEntryFallback) 21 0
      (SamplerBinadeVM.binade_code_outside 21 (Or.inr (by decide))) (fun _ h=>h) M entry
  · exact subroutine_source_literal_bound (SamplerEntryVM.entryLogVEmbedding SamplerEntryVM.cachedEntryFallback) 26 0
      (SamplerLogVM.log_code_outside 26 (Or.inr (by decide))) (fun _ h=>h) M entry

theorem main_sampler_resources (n kd kp:ℕ) (hv:Valid n kd kp):
    SamplerMatrixVM.MatrixNaturalResources (mainNativeEnvelope n kd kp)
      (requestParameters n kd kp).mU (requestParameters n kd kp).J:=by
  let M:=mainNativeEnvelope n kd kp
  have basic:=main_envelope_basic n kd kp hv
  have powers:=main_envelope_power_two n kd kp hv
  have literal:=fixed_native_literal_bound mainProgram M basic.2.2.1
  have sampler:=main_sampler_literal_bounds M literal
  exact ⟨by have:=basic.1;omega,powers.2.2.1,main_envelope_series_budget n kd kp hv,
    sampler.1,sampler.2.1,sampler.2.2.1,sampler.2.2.2.1,sampler.2.2.2.2,basic.2.2.2.1⟩

end SchurFormal.MainVM
