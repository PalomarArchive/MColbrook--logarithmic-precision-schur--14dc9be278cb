module
public import Schur.LocalSplitWorkspace
public import Schur.QRFactorTwoMatrices
public import Schur.CheckedNewtonMemoryRegion
public section
namespace SchurFormal.LocalSplitVM
open SchurFormal.LocalSplitWorkspace SchurFormal.QRFactorVM
set_option autoImplicit false

theorem range_memory_outside (w m a : ℕ) (ha : a<w ∨ envelope w m≤a) :
    (a<rangeA w m ∨ rangeA w m+2*m*m≤a) ∧
    (a<rangeR w m ∨ rangeR w m+2*m*m≤a) ∧
    (a<rangeU w m ∨ rangeU w m+2*m*m≤a) ∧
    FactorScratchOutside m (rangeScratch w m) a := by
  have room:=range_workspace_room w m
  rcases ha with h|h
  · dsimp [rangeA,rangeR,rangeU,FactorScratchOutside,rangeScratch]
    exact ⟨Or.inl (by omega),Or.inl (by omega),Or.inl (by omega),Or.inl (by omega)⟩
  · refine ⟨Or.inr ?_,Or.inr ?_,Or.inr ?_,Or.inr (by omega)⟩
    all_goals dsimp [rangeA,rangeR,rangeU,envelope] at *; nlinarith

theorem newton_memory_outside (w m a : ℕ) (ha : a<w ∨ envelope w m≤a) :
    CheckedNewtonVM.NewtonMemoryOutside m (yBase w m) (inverseR w m)
      (inverseU w m) (inverseX w m) (inverseScratch w m) a := by
  have room:=inverse_workspace_room w m
  rcases ha with h|h
  · apply CheckedNewtonVM.memoryOutside_of_before
    all_goals dsimp [yBase,inverseR,inverseU,inverseX,inverseScratch] at *;nlinarith
  · apply CheckedNewtonVM.memoryOutside_of_after m _ _ _ _ _ (envelope w m) a
    all_goals first
      | omega
      | (dsimp [yBase,inverseR,inverseU,inverseX,inverseScratch,envelope];nlinarith)

#print axioms range_memory_outside
#print axioms newton_memory_outside
end SchurFormal.LocalSplitVM
