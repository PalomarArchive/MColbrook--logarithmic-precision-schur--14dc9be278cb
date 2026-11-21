module
public import Schur.BFSLevelNontrivialRank
public import Schur.BFSLevelTrivialRanks
public import Schur.BFSPhysicalExtreme
public section
namespace SchurFormal.BFSLevelVM
open SchurFormal.Operational SubdivisionValue BFSPhysical CellStorage
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
attribute [-simp] level_extraNaturals level_extraLabels level_realRegisters

@[expose] def rankReturnSteps (m rank : ℕ) : ℕ :=
  if rank=0 then 21 else if rank=m then 22 else 118

/-- Every admissible decoded rank updates the physical partition by exactly
the source children, including both extreme-rank branches. -/
theorem rank_partition_return {inputOrder cap : ℕ}
    (k : LocalSplitKernel) (A : Matrix (Fin inputOrder) (Fin inputOrder) ℂ)
    (tape : Fin cap → Bool) (s : MachineState (levelProgram k)) (horizontal : Bool)
    (n marker cells : ℕ) (pre post : List BlockNode) (node : BlockNode)
    (rank : Fin (node.order+1))
    (rep : PhysicalPartition s.memory n marker cells (pre++node::post))
    (hpc : s.pc=controlLabel k 101 (by decide)) (hs : s.status=.running)
    (hh : s.naturals 22=if horizontal then 1 else 0)
    (hStart : s.naturals 3=(pre.map BlockNode.order).sum)
    (hStop : s.naturals 4=s.naturals 3+node.order)
    (hOrder : s.naturals 5=node.order) (hRank : s.naturals 6=rank.val)
    (hMarker : s.naturals 11=marker) (hCells : s.naturals 13=cells)
    (hz : s.naturals 30=0) (h1 : s.naturals 31=1) (h2 : s.naturals 29=2)
    (hsep : cells+4*n ≤ marker ∨ marker+n+1 ≤ cells)
    (hone : realValue (s.reals 9)≠0)
    (hcut : realValue (s.reals 5)=node.cell.midpoint horizontal) :
    ∃ T, T=rankReturnSteps node.order rank.val ∧ T ≤ 118 ∧
      let f := runFrom (levelProgram k) A tape s T
      f.pc=controlLabel k 12 (by decide) ∧ f.status=.running ∧
      f.precision=s.precision ∧ f.usedBits=s.usedBits ∧
      f.naturals 3=s.naturals 3+node.order ∧
      f.naturals 8=s.naturals 8+(splitChildren node horizontal rank).length-1 ∧
      PhysicalPartition f.memory n marker cells (pre++splitChildren node horizontal rank++post) ∧
      CounterFrame k s f := by
  by_cases hZero : rank.val=0
  · obtain ⟨hPC,hStatus,hMemory,hPrecision,hBits,hNext,hNat,hCounters,hReal⟩ :=
      trivial_rank_return k A tape s horizontal false hpc hs hh
        (by simpa only [Bool.false_eq_true,if_false,hRank] using hZero) hz h1 h2
    refine ⟨21,by simp [rankReturnSteps,hZero],by decide,hPC,hStatus,hPrecision,hBits,hNext.trans hStop,?_,?_,hCounters⟩
    · have hEight := hNat 8 (by change 8<24;decide) (by intro heq;have hv:=congrArg Fin.val heq;change (8:ℕ)=3 at hv;omega)
      change (runFrom (levelProgram k) A tape s 21).naturals 8=s.naturals 8 at hEight
      simpa only [splitChildren,if_pos hZero,List.length_cons,List.length_nil,Nat.zero_add,
        Nat.add_sub_cancel] using hEight
    · change (runFrom (levelProgram k) A tape s 21).memory=_ at hMemory
      rw [hMemory,hCells,hStart]
      simpa only [splitChildren,if_pos hZero,List.append_assoc,List.singleton_append] using
        physicalPartition_extreme s.memory n marker cells pre post node horizontal false
          (s.reals 5) rep hsep hcut
  by_cases hFull : rank.val=node.order
  · obtain ⟨hPC,hStatus,hMemory,hPrecision,hBits,hNext,hNat,hCounters,hReal⟩ :=
      trivial_rank_return k A tape s horizontal true hpc hs hh
        (by simp only [Bool.true_eq,if_true];constructor;omega;omega) hz h1 h2
    refine ⟨22,by simp only [rankReturnSteps,if_neg hZero,if_pos hFull],by decide,hPC,hStatus,hPrecision,hBits,hNext.trans hStop,?_,?_,hCounters⟩
    · have hEight := hNat 8 (by change 8<24;decide) (by intro heq;have hv:=congrArg Fin.val heq;change (8:ℕ)=3 at hv;omega)
      change (runFrom (levelProgram k) A tape s 22).naturals 8=s.naturals 8 at hEight
      simpa only [splitChildren,if_neg hZero,if_pos hFull,List.length_cons,List.length_nil,
        Nat.zero_add,Nat.add_sub_cancel] using hEight
    · change (runFrom (levelProgram k) A tape s 22).memory=_ at hMemory
      rw [hMemory,hCells,hStart]
      simpa only [splitChildren,if_neg hZero,if_pos hFull,List.append_assoc,List.singleton_append] using
        physicalPartition_extreme s.memory n marker cells pre post node horizontal true
          (s.reals 5) rep hsep hcut
  · have hr : 0<s.naturals 6 := by omega
    have hm : s.naturals 6<s.naturals 5 := by have hi:=rank.isLt;omega
    obtain ⟨hPC,hStatus,hMemory,hPrecision,hBits,hNext,hCount,hNat,hCounters,hReal⟩ :=
      nontrivial_rank_return k A tape s horizontal hpc hs hh hr hm hz h1 h2
    refine ⟨118,by simp [rankReturnSteps,hZero,hFull],le_rfl,hPC,hStatus,hPrecision,hBits,hNext.trans hStop,?_,?_,hCounters⟩
    · simpa only [splitChildren,if_neg hZero,if_neg hFull,List.length_cons,List.length_nil,
        Nat.zero_add,show s.naturals 8+2-1=s.naturals 8+1 by omega] using hCount
    · rw [hMemory]
      let entered : MachineState (levelProgram k) := {s with pc:=controlLabel k 110 (by decide)}
      let u := projectState (copyEmbedding k).toRegisterEmbedding 0 (cellCopySetupAfter k entered)
      have hu : u.memory=s.memory := rfl
      have hp := physicalPartition_nontrivial u n marker cells pre post node rank.val horizontal
        (s.reals 5) (s.reals 9) (by rw [hu];exact rep) (by omega) (by have hi:=rank.isLt;omega)
          hsep hone hcut
      dsimp only [u,entered] at hp
      simpa only [splitChildren,if_neg hZero,if_neg hFull,List.cons_append,List.nil_append,List.append_assoc,
        hCells,hStart,hMarker,hRank,Nat.add_assoc] using hp

attribute [simp] level_extraNaturals level_extraLabels level_realRegisters
end SchurFormal.BFSLevelVM
