module
public import Schur.QRFactorKernel
public import Schur.QRLinkedLiteralBounds
public import Schur.QRNormBounds
public import Schur.QRAxpyBounds
public import Schur.QRNormalizeBounds
public import Schur.QRApplyLiteralBounds
public import Schur.FillBounds
public import Schur.StridedFillBounds
public import Schur.MaskBounds
public section
namespace SchurFormal.Operational
open NativeControl.Compiler
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 65536

theorem native_literal_bound_of_no_native_writes (P:Program) (M:ℕ)
    (hNo:∀pc,∀r,¬writesNatural (P.code pc) r) : NativeLiteralBound P M := by
  intro pc dst k next hc
  have h:=hNo pc dst
  rw [hc] at h
  simp [writesNatural] at h

end SchurFormal.Operational
namespace SchurFormal.QRUnitVM
open Operational NativeControl.Compiler

theorem unit_literal_bound (M:ℕ) (hM:2≤M) : NativeLiteralBound unitProgram M := by
  apply linkedProgram_natural_literal_bound unitShape unitConstants unitFallback unitBlocks M
  · intro pc dst k next hc
    unfold unitFallback at hc
    split at hc <;> cases hc <;> omega
  · intro b hb
    simp only [unitBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl
    · exact QRNormVM.norm_literal_bound M hM
    · exact native_literal_bound_of_no_native_writes _ M QRPhaseVM.phase_no_native_writes
    · exact QRAxpyVM.axpy_literal_bound M hM
    · exact native_literal_bound_of_no_native_writes _ M QRLeadingVM.leading_no_native_writes
    · exact QRNormVM.norm_literal_bound M hM
    · exact QRNormalizeVM.normalize_literal_bound M hM

end SchurFormal.QRUnitVM
namespace SchurFormal.QRTriMaskVM
open Operational NativeControl.Compiler

theorem triMask_literal_bound (M:ℕ) (hM:2≤M) : NativeLiteralBound triMaskProgram M := by
  apply linkedProgram_natural_literal_bound triMaskShape triMaskConstants triMaskFallback triMaskBlocks M
  · intro pc dst k next hc
    unfold triMaskFallback at hc
    split at hc <;> cases hc <;> omega
  · intro b hb
    simp only [triMaskBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl
    · exact FillVM.fill_literal_bound M hM
    · exact FillVM.fill_literal_bound M hM
    · exact MaskVM.mask_literal_bound M hM

end SchurFormal.QRTriMaskVM
namespace SchurFormal.QRFactorVM
open Operational NativeControl.Compiler

theorem factor_literal_bound (M:ℕ) (hM:2≤M) : NativeLiteralBound factorProgram M := by
  apply linkedProgram_natural_literal_bound factorShape factorConstants factorFallback factorBlocks M
  · intro pc dst k next hc
    unfold factorFallback at hc
    split at hc <;> cases hc <;> omega
  · intro b hb
    simp only [factorBlocks,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact CopyVM.copy_literal_bound M hM
    · exact FillVM.fill_literal_bound M hM
    · exact StridedFillVM.stridedFill_literal_bound M hM
    · exact CopyVM.copy_literal_bound M hM
    · exact FillVM.fill_literal_bound M hM
    · exact QRUnitVM.unit_literal_bound M hM
    · exact QRApplyVM.apply_literal_bound M hM
    · exact QRTriMaskVM.triMask_literal_bound M hM

end SchurFormal.QRFactorVM
