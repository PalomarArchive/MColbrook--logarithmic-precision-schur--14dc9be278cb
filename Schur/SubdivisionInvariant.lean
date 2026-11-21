module
public import Schur.SubdivisionNumericInvariant
public import Schur.PartitionSpectralCells
public import Schur.SubdivisionMaskInvariant
public import Schur.SubdivisionEntryBudget
public section
namespace SchurFormal.SubdivisionValue
open CellSubdivision
set_option backward.isDefEq.respectTransparency false

structure SubdivisionInvariant {n : ℕ}
    (M0 : Matrix (Fin n) (Fin n) ℂ) (lam0 : Fin n→ℂ)
    (root : Cell) (q d eta : ℝ) (k : ℕ) (s : State n) : Prop where
  numeric : NumericState M0 q d k s
  positive : PositiveNodes s.nodes
  total : (s.nodes.map BlockNode.order).sum=n
  masked : maskedValue s.nodes s.S=s.S
  depth : CellDepth root k s.nodes
  cells : PartitionSpectralCells s.S s.nodes lam0 eta
  entries : EntryBudget n s.nodes s.usedEntries

theorem initialState_invariant {n : ℕ} (hn : 0 < n)
    (M0 : Matrix (Fin n) (Fin n) ℂ) (lam0 : Fin n→ℂ)
    (q d eta alphaX alphaY : ℝ) (start used : ℕ)
    (hx : |alphaX| ≤ 1) (hy : |alphaY| ≤ 1)
    (hnorm : ∀ i,‖lam0 i‖ ≤ 2) (hused : used ≤ n^2) :
    SubdivisionInvariant M0 lam0 (rootCell alphaX alphaY) q d eta 0
      (initialState M0 alphaX alphaY start used) := by
  refine ⟨initialState_numeric M0 q d alphaX alphaY start used,?_,?_,
    initialState_mask_fixed M0 alphaX alphaY start used,
    initialState_cellDepth M0 alphaX alphaY start used,
    initialState_spectralCells M0 lam0 eta alphaX alphaY start used hx hy hnorm,
    initialState_entryBudget M0 alphaX alphaY start used hused⟩
  · intro node hm
    simp only [initialState,List.mem_singleton] at hm
    subst node
    exact hn
  · simp [initialState]
end SchurFormal.SubdivisionValue
