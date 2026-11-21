module
public import Schur.CheckedSignIteration
public import Schur.ComputedTraceRankSource
public import Schur.SamplerMatrixValue
public import Schur.RangeFormation
public import Schur.CellSubdivision
public import Schur.PartitionRefinement
public section
namespace SchurFormal.SubdivisionValue
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
open ActualSignIteration CellSubdivision

structure LocalSplitResult (m : ℕ) where
  rank : Fin (m+1)
  basis : Matrix (Fin m) (Fin m) ℂ
  nextBit : ℕ
  nextEntry : ℕ

@[expose] noncomputable def roundedRangeProduct (b : ℕ) {m r : ℕ} (hr : r≤m)
    (Pt : Matrix (Fin m) (Fin m) ℂ) (Oh : Matrix (Fin m) (Fin r) ℂ) :
    Matrix (Fin m) (Fin r) ℂ :=
  qrThinColumns hr (roundedMatrixMul b Pt (qrPadToSquare hr Oh))

theorem roundedRangeProduct_append (b r s : ℕ) (hr : r≤r+s)
    (Pt : Matrix (Fin (r+s)) (Fin (r+s)) ℂ) (Oh : Matrix (Fin (r+s)) (Fin r) ℂ) :
    roundedRangeProduct b hr Pt Oh=RectangularRange.roundedRectangularMul b r s Pt Oh := by
  simp only [roundedRangeProduct,qrThinColumns_eq_firstColumns,qrPadToSquare_eq_padRight,
    RectangularRange.roundedRectangularMul]

/-- All local numerical work is explicit. The only random inputs are words
from the finite tape, and every exceptional branch returns none. -/
@[expose] noncomputable def localSplitValue {cap m : ℕ}
    (tape : FairBitTape cap) (b N J ell width entryCap : ℕ) (R : ℝ)
    (horizontal : Bool) (cut : ℝ) (C : Matrix (Fin m) (Fin m) ℂ)
    (start used : ℕ) : Option (LocalSplitResult m) := do
  let Y ← checkedNewtonOrbit b R (roundedInitialShift b horizontal C cut) N
  let Pt ← guardedMatrix R (ComputedProjector.roundedProjector b Y)
  let rank ← TraceRank.traceRank b m (RoundedSum.roundedTrace b Pt)
  if hr : rank≤m then
    let rankFin : Fin (m+1) := ⟨rank,Nat.lt_succ_of_le hr⟩
    if rank=0 ∨ rank=m then
      some ⟨rankFin,1,start,used⟩
    else do
      let sample ← samplerMatrixAt tape start used entryCap b J ell width m rank
      let Oh ← guardedMatrix R (qrPadToSquare hr sample.1)
      let A ← guardedMatrix R
        (qrPadToSquare hr (qrThinColumns hr (roundedMatrixMul b Pt Oh)))
      let qr ← qrHouseholderChecked b A
      let Z ← guardedMatrix R qr.1
      let _ ← guardedMatrix R qr.2
      some ⟨rankFin,Z,sample.2.1,sample.2.2⟩
  else none

structure BlockNode where
  order : ℕ
  cell : Cell

@[expose] noncomputable def splitChildren (node : BlockNode) (horizontal : Bool)
    (rank : Fin (node.order+1)) : List BlockNode :=
  if rank.val=0 then [⟨node.order,node.cell.bisect horizontal false⟩]
  else if rank.val=node.order then [⟨node.order,node.cell.bisect horizontal true⟩]
  else [⟨rank.val,node.cell.bisect horizontal true⟩,
    ⟨node.order-rank.val,node.cell.bisect horizontal false⟩]

theorem splitChildren_sum (node : BlockNode) (horizontal : Bool)
    (rank : Fin (node.order+1)) :
    ((splitChildren node horizontal rank).map BlockNode.order).sum=node.order := by
  unfold splitChildren
  split_ifs <;> simp
  have hr := rank.isLt
  omega

theorem splitChildren_positive (node : BlockNode) (horizontal : Bool)
    (rank : Fin (node.order+1)) (hnode : 0<node.order) :
    PartitionRefinement.Positive ((splitChildren node horizontal rank).map BlockNode.order) := by
  unfold splitChildren
  split_ifs with h0 hm
  · intro k hk
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hk
    simpa only [hk] using hnode
  · intro k hk
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hk
    simpa only [hk] using hnode
  · intro k hk
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hk
    have hr := rank.isLt
    rcases hk with rfl|rfl <;> omega

theorem splitChildren_length (node : BlockNode) (horizontal : Bool)
    (rank : Fin (node.order+1)) :
    (splitChildren node horizontal rank).length =
      if rank.val=0 ∨ rank.val=node.order then 1 else 2 := by
  unfold splitChildren
  split_ifs <;> simp_all

theorem splitChildren_reserved_step (pre post : List ℕ) (node : BlockNode)
    (horizontal : Bool) (rank : Fin (node.order+1))
    (h0 : rank.val≠0) (hm : rank.val≠node.order) :
    PartitionRefinement.Step (pre++node.order::post)
      (pre++((splitChildren node horizontal rank).map BlockNode.order)++post)
      (node.order*rank.val) := by
  have hr := rank.isLt
  simpa only [splitChildren,ite_eq_right h0,ite_eq_right hm,List.map_cons,List.map_nil,
    List.append_assoc,List.cons_append,List.nil_append] using
    PartitionRefinement.Step.split pre post node.order rank.val (by omega) (by omega)
end SchurFormal.SubdivisionValue
