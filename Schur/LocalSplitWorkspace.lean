module
public import Schur.BFSHeapLayout
public import Schur.QRApplyLayout
public import Schur.QRFactorControl
public section
namespace SchurFormal.LocalSplitWorkspace
set_option autoImplicit false
set_option maxHeartbeats 1200000

@[expose] def yBase (w _m : ℕ) : ℕ := w
@[expose] def inverseR (w m : ℕ) : ℕ := w+2*m*m
@[expose] def inverseU (w m : ℕ) : ℕ := w+4*m*m
@[expose] def inverseX (w m : ℕ) : ℕ := w+6*m*m
@[expose] def inverseScratch (w m : ℕ) : ℕ := w+8*m*m+4*m
@[expose] def rangeO (w m : ℕ) : ℕ := w+2*m*m
@[expose] def rangeA (w m : ℕ) : ℕ := w+4*m*m
@[expose] def rangeR (w m : ℕ) : ℕ := w+6*m*m
@[expose] def rangeU (w m : ℕ) : ℕ := w+8*m*m
@[expose] def rangeScratch (w m : ℕ) : ℕ := w+10*m*m+4*m
@[expose] def qTemporary (w m : ℕ) : ℕ := w+20*m*m+16*m
@[expose] def sampleBase (w m : ℕ) : ℕ := w+40*m*m
@[expose] def envelope (w m : ℕ) : ℕ := w+128*(m+1)^2

theorem inverse_layout (w m : ℕ) :
    yBase w m+2*m*m ≤ inverseR w m ∧
      inverseR w m+2*m*m ≤ inverseU w m ∧
      inverseU w m+2*m*m ≤ inverseX w m ∧
      inverseU w m+2*m*m+2*m ≤ inverseScratch w m := by
  dsimp [yBase,inverseR,inverseU,inverseX,inverseScratch]
  constructor <;> (try constructor) <;> (try constructor) <;> nlinarith

theorem range_layout (w m : ℕ) :
    yBase w m+2*m*m ≤ rangeO w m ∧ rangeO w m+2*m*m ≤ rangeA w m ∧
      rangeA w m+2*m*m ≤ rangeR w m ∧ rangeR w m+2*m*m ≤ rangeU w m ∧
      rangeU w m+2*m*m+2*m ≤ rangeScratch w m ∧
      rangeU w m+2*m*m ≤ qTemporary w m := by
  dsimp [yBase,rangeO,rangeA,rangeR,rangeU,rangeScratch,qTemporary]
  repeat' constructor
  all_goals nlinarith

theorem inverse_workspace_room (w m : ℕ) :
    QRApplyVM.applyWorkspaceEnd m (QRFactorVM.factorApplyWork m (inverseScratch w m))+1 ≤ envelope w m := by
  dsimp [QRApplyVM.applyWorkspaceEnd,QRApplyVM.applyOutBase,QRApplyVM.applyRightBase,
    QRFactorVM.factorApplyWork,inverseScratch,envelope]
  nlinarith

theorem range_workspace_room (w m : ℕ) :
    QRApplyVM.applyWorkspaceEnd m (QRFactorVM.factorApplyWork m (rangeScratch w m))+1 ≤ envelope w m := by
  dsimp [QRApplyVM.applyWorkspaceEnd,QRApplyVM.applyOutBase,QRApplyVM.applyRightBase,
    QRFactorVM.factorApplyWork,rangeScratch,envelope]
  nlinarith

theorem inverse_output_room (w m : ℕ) : inverseX w m+2*m*m ≤ envelope w m := by
  dsimp [inverseX,envelope]
  nlinarith

theorem qTemporary_room (w m : ℕ) : qTemporary w m+2*m*m ≤ envelope w m := by
  dsimp [qTemporary,envelope]
  nlinarith

theorem sample_room (w m r : ℕ) (hr : r ≤ m) : sampleBase w m+2*m*r ≤ envelope w m := by
  have hm := Nat.mul_le_mul_left m hr
  dsimp [sampleBase,envelope]
  nlinarith

theorem qTemporary_before_sample (w m : ℕ) (hm : 1 ≤ m) :
    qTemporary w m+2*m*m ≤ sampleBase w m := by
  dsimp [qTemporary,sampleBase]
  nlinarith

theorem envelope_fits_stride (n m : ℕ) (hm : m ≤ n) :
    envelope (BFSHeap.base n .workspace) m ≤ BFSHeap.base n .cells := by
  have hpow : (m+1)^2 ≤ (n+1)^2 := by
    simpa only [pow_two] using Nat.mul_le_mul (show m+1 ≤ n+1 by omega) (show m+1 ≤ n+1 by omega)
  have hscaled := Nat.mul_le_mul (show 128 ≤ (2:ℕ)^20 by decide) hpow
  dsimp [envelope,BFSHeap.base,BFSHeap.slot,BFSHeap.stride]
  nlinarith

theorem basis_before_workspace (n m : ℕ) (hm : m ≤ n) :
    BFSHeap.base n .localBasis+2*m*m ≤ BFSHeap.base n .workspace := by
  have hs := BFSHeap.region_separated n .localBasis .workspace (by decide)
  have hsq := Nat.mul_le_mul hm hm
  simpa only [BFSHeap.length] using (show BFSHeap.base n .localBasis+2*m*m ≤
    BFSHeap.base n .workspace by dsimp [BFSHeap.length] at hs;nlinarith)

#print axioms inverse_layout
#print axioms range_layout
#print axioms inverse_workspace_room
#print axioms range_workspace_room
#print axioms inverse_output_room
#print axioms qTemporary_room
#print axioms sample_room
#print axioms qTemporary_before_sample
#print axioms envelope_fits_stride
#print axioms basis_before_workspace
end SchurFormal.LocalSplitWorkspace
