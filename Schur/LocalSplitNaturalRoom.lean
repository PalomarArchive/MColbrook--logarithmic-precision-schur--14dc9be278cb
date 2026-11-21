module
public import Schur.LocalSplitWorkspace
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.LocalSplitWorkspace
set_option autoImplicit false

theorem split_inverse_natural_room (w m M:ℕ) (h:envelope w m≤M) :
    yBase w m+2*m*m+1≤M ∧ inverseR w m+2*m*m+1≤M ∧
    inverseU w m+2*m*m+1≤M ∧ inverseX w m+2*m*m+1≤M ∧
    QRApplyVM.applyWorkspaceEnd m (QRFactorVM.factorApplyWork m (inverseScratch w m))+1≤M := by
  refine ⟨?_,?_,?_,?_,(inverse_workspace_room w m).trans h⟩
  all_goals dsimp [yBase,inverseR,inverseU,inverseX,envelope] at *;nlinarith

#print axioms split_inverse_natural_room
end SchurFormal.LocalSplitVM
