module
public import Schur.BFSLevelRankPartition
public import Schur.BFSCellMutation
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical CellStorage
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 65536
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- The marker partition depends on the decoded rank, independently of the
numerical basis and of whether the stored cut is a mathematical midpoint. -/
theorem rank_return_marker_partition {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap→Bool) (s : MachineState (levelProgram k)) (horizontal : Bool)
    (n marker cells : ℕ) (pre post : List BlockNode) (node : BlockNode)
    (rank : Fin (node.order+1)) (hm : 0<node.order)
    (hbound : (pre.map BlockNode.order).sum+node.order≤n)
    (hpc : s.pc=controlLabel k 101 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0)
    (hStart : s.naturals 3=(pre.map BlockNode.order).sum)
    (hOrder : s.naturals 5=node.order) (hRank : s.naturals 6=rank.val)
    (hMarker : s.naturals 11=marker) (hCells : s.naturals 13=cells)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (hsep : cells+4*n≤marker ∨ marker+n+1≤cells) (hone : realValue (s.reals 9)≠0)
    (hmarkers : ∀i,i≤n →
      (realValue (s.memory (marker+i))=0 ↔ partitionMarker (pre++node::post) n i=false)) :
    ∀i,i≤n →
      (realValue ((runFrom (levelProgram k) A tape s (rankReturnSteps node.order rank.val)).memory
        (marker+i))=0 ↔ partitionMarker (pre++splitChildren node horizontal rank++post) n i=false) := by
  have hstart : (pre.map BlockNode.order).sum<n := by omega
  by_cases hZero : rank.val=0
  · have result := trivial_rank_return k A tape s horizontal false hpc hs hh
      (by simpa only [Bool.false_eq_true,if_false,hRank] using hZero) hz h1 h2
    have memory := result.2.2.1
    change (runFrom (levelProgram k) A tape s 21).memory=_ at memory
    intro i hi
    simp only [rankReturnSteps,if_pos hZero,splitChildren,List.singleton_append,List.append_assoc]
    rw [memory,hCells,hStart]
    rw [bisectStoredCell_marker s.memory cells marker n _ i horizontal false (s.reals 5) hstart hi hsep]
    rw [partitionMarker_replace_order pre post node ⟨node.order,node.cell.bisect horizontal false⟩ rfl]
    exact hmarkers i hi
  by_cases hFull : rank.val=node.order
  · have result := trivial_rank_return k A tape s horizontal true hpc hs hh
      (by simp only [Bool.true_eq,if_true];constructor;omega;omega) hz h1 h2
    have memory := result.2.2.1
    change (runFrom (levelProgram k) A tape s 22).memory=_ at memory
    intro i hi
    simp only [rankReturnSteps,if_neg hZero,if_pos hFull,splitChildren,List.singleton_append,List.append_assoc]
    rw [memory,hCells,hStart]
    rw [bisectStoredCell_marker s.memory cells marker n _ i horizontal true (s.reals 5) hstart hi hsep]
    rw [partitionMarker_replace_order pre post node ⟨node.order,node.cell.bisect horizontal true⟩ rfl]
    exact hmarkers i hi
  · have hr : 0<s.naturals 6 := by omega
    have hlt : s.naturals 6<s.naturals 5 := by have hrank:=rank.isLt;omega
    have result := nontrivial_rank_return k A tape s horizontal hpc hs hh hr hlt hz h1 h2
    have memory := result.2.2.1
    let entered : MachineState (levelProgram k) := {s with pc:=controlLabel k 110 (by decide)}
    let u := projectState (copyEmbedding k).toRegisterEmbedding 0 (cellCopySetupAfter k entered)
    let m0 := (CopyVM.copyAfter u (cellCopyConfig cells (pre.map BlockNode.order).sum
      ((pre.map BlockNode.order).sum+rank.val))).memory
    let m1 := bisectStoredCell m0 cells (pre.map BlockNode.order).sum horizontal true (s.reals 5)
    let m2 := bisectStoredCell m1 cells ((pre.map BlockNode.order).sum+rank.val) horizontal false (s.reals 5)
    let lower : BlockNode := ⟨rank.val,node.cell.bisect horizontal true⟩
    let upper : BlockNode := ⟨node.order-rank.val,node.cell.bisect horizontal false⟩
    have hchild : (pre.map BlockNode.order).sum+rank.val<n := by have hrank:=rank.isLt;omega
    have same := copied_bisected_markers u cells marker n (pre.map BlockNode.order).sum rank.val
      horizontal (s.reals 5) hstart hchild hsep
    have previous : ∀i,i≤n → (realValue (m2 (marker+i))=0 ↔ partitionMarker (pre++node::post) n i=false) := by
      intro i hi
      have sameHere : m2 (marker+i)=s.memory (marker+i) := same i hi
      rw [sameHere]
      exact hmarkers i hi
    have updated := marker_store_split m2 marker n pre post node lower upper rank.val rfl rfl
      (by omega) (by have hrank:=rank.isLt;omega) (s.reals 9) hone previous
    intro i hi
    simp only [rankReturnSteps,if_neg hZero,if_neg hFull,splitChildren,List.cons_append,List.nil_append,List.append_assoc]
    rw [memory]
    have target := updated i hi
    dsimp only [u,entered,m0,m1,m2,lower,upper] at target
    simpa only [hCells,hStart,hRank,hMarker,Nat.add_assoc] using target

#print axioms rank_return_marker_partition
attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
