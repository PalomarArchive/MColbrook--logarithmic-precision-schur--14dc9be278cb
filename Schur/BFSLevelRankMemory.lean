module
public import Schur.BFSLevelRankPartition
public import Schur.BFSCellMemoryFrame
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue CellStorage
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

/-- Structural rank dispatch changes only cell endpoints and a possible new
marker. In particular, it preserves S, Q, the assembled frame and old snapshot. -/
theorem rank_return_memory_outside {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap → Bool) (s : MachineState (levelProgram k)) (horizontal : Bool)
    (n m start cells marker : ℕ) (rank : Fin (m+1))
    (hm : 0<m) (hbound : start+m ≤ n)
    (hpc : s.pc=controlLabel k 101 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0)
    (hStart : s.naturals 3=start) (hOrder : s.naturals 5=m)
    (hRank : s.naturals 6=rank.val) (hCells : s.naturals 13=cells)
    (hMarker : s.naturals 11=marker)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2) :
    ∀ a, (a<cells ∨ cells+4*n ≤ a) → (a<marker ∨ marker+n<a) →
      (runFrom (levelProgram k) A tape s (rankReturnSteps m rank.val)).memory a=s.memory a := by
  intro a ha hmark
  have hstart : start<n := by omega
  by_cases hZero : rank.val=0
  · have h := trivial_rank_return k A tape s horizontal false hpc hs hh
      (by simpa only [Bool.false_eq_true,if_false,hRank] using hZero) hz h1 h2
    have hMemory := h.2.2.1
    change (runFrom (levelProgram k) A tape s 21).memory=_ at hMemory
    simp only [rankReturnSteps,if_pos hZero]
    rw [hMemory,hCells,hStart]
    exact bisectStoredCell_outside s.memory cells n start horizontal false (s.reals 5) hstart a ha
  by_cases hFull : rank.val=m
  · have h := trivial_rank_return k A tape s horizontal true hpc hs hh
      (by simp only [Bool.true_eq,if_true];constructor;omega;omega) hz h1 h2
    have hMemory := h.2.2.1
    change (runFrom (levelProgram k) A tape s 22).memory=_ at hMemory
    simp only [rankReturnSteps,if_neg hZero,if_pos hFull]
    rw [hMemory,hCells,hStart]
    exact bisectStoredCell_outside s.memory cells n start horizontal true (s.reals 5) hstart a ha
  · have hr : 0<s.naturals 6 := by omega
    have hf : s.naturals 6<s.naturals 5 := by have hi:=rank.isLt;omega
    have h := nontrivial_rank_return k A tape s horizontal hpc hs hh hr hf hz h1 h2
    have hMemory := h.2.2.1
    simp only [rankReturnSteps,if_neg hZero,if_neg hFull]
    rw [hMemory]
    let entered : MachineState (levelProgram k) := {s with pc:=controlLabel k 110 (by decide)}
    let u := projectState (copyEmbedding k).toRegisterEmbedding 0 (cellCopySetupAfter k entered)
    have hchild : start+rank.val<n := by have hi:=rank.isLt;omega
    have hOutside := copied_bisected_marked_outside u cells marker n start rank.val horizontal
      (s.reals 5) (s.reals 9) hstart hchild a ha hmark
    have hu : u.memory=s.memory := rfl
    rw [hu] at hOutside
    dsimp only [u,entered] at hOutside
    simpa only [hCells,hStart,hRank,hMarker,Nat.add_assoc] using hOutside

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
