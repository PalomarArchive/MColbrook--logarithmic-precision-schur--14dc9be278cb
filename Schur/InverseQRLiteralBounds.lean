module
public import Schur.InverseQRProgram
public import Schur.InverseSolveInnerBounds
public import Schur.QRCompositeLiteralBounds
public section
namespace SchurFormal.InverseQRVM
open Operational NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

theorem inverse_literal_bound (M:ℕ) (hM:2≤M) : NativeLiteralBound inverseProgram M := by
  apply linkedProgram_natural_literal_bound inverseShape inverseConstants inverseFallback inverseBlocks M
  · intro pc dst k next hc
    unfold inverseFallback at hc
    split at hc <;> cases hc <;> omega
  · intro b hb
    simp only [inverseBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl
    · exact QRFactorVM.factor_literal_bound M hM
    · exact InverseSolveVM.solve_literal_bound M hM

end SchurFormal.InverseQRVM
