module
public import Schur.QRApplyKernel
public import Schur.QRLinkedLiteralBounds
public import Schur.QRReverseBounds
public import Schur.QRDotBounds
public import Schur.QRAxpyBounds
public import Schur.CopyBounds
public import Schur.QRScalarNaturalBounds
public section
namespace SchurFormal.QRApplyVM
open SchurFormal.Operational SchurFormal.NativeControl.Compiler
open SchurFormal.QRReverseVM SchurFormal.QRDotVM SchurFormal.QRAxpyVM
open SchurFormal.QRCoefficientVM SchurFormal.CopyVM
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

theorem apply_literal_bound (M : ℕ) (hM : 2≤M) : NativeLiteralBound applyProgram M := by
  apply linkedProgram_natural_literal_bound applyShape applyConstants applyFallback applyBlocks M
  · intro pc dst k next hc
    unfold applyFallback at hc
    split at hc <;> cases hc <;> omega
  · have coefficient : NativeLiteralBound coefficientProgram M := by
      intro pc dst k next hc
      have hw := coefficient_no_native_writes pc dst
      rw [hc] at hw
      simp [writesNatural] at hw
    intro b hb
    simp only [applyBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact reverse_literal_bound M hM
    · exact reverse_literal_bound M hM
    · exact dot_literal_bound M hM
    · exact coefficient
    · exact axpy_literal_bound M hM
    · exact copy_literal_bound M hM

end SchurFormal.QRApplyVM
