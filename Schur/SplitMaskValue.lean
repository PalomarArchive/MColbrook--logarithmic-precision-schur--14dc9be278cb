module
public import Schur.PartitionMaskValue
public import Schur.SourceLocalSplit
public section
open scoped Matrix Matrix.Norms.L2Operator
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

theorem maskedValue_singleton (node : BlockNode)
    (A : Matrix (Fin node.order) (Fin node.order) ℂ) : maskedValue [node] A=A := by
  ext i j
  have hi : 0 ≤ i.val ∧ i.val < 0+node.order := by simpa using i.isLt
  simp [maskedValue,rowBlockStart,hi]

theorem maskedValue_splitChildren (node : BlockNode) (horizontal : Bool)
    (rank : Fin (node.order+1)) (A : Matrix (Fin node.order) (Fin node.order) ℂ) :
    maskedValue (splitChildren node horizontal rank) A-A=
      -RangeAlignment.lowerLeftMask (fun i => decide (i.val < rank.val)) A := by
  by_cases h0 : rank.val=0
  · have he : RangeAlignment.lowerLeftMask (fun i : Fin node.order => decide (i.val < rank.val)) A=0 :=
      lowerLeftMask_trivial_rank rank.val (Or.inl h0) A
    simp only [splitChildren,ite_eq_left h0]
    rw [maskedValue_singleton,sub_self,he,neg_zero]
  by_cases hm : rank.val=node.order
  · have he : RangeAlignment.lowerLeftMask (fun i : Fin node.order => decide (i.val < rank.val)) A=0 :=
      lowerLeftMask_trivial_rank rank.val (Or.inr hm) A
    simp only [splitChildren,ite_eq_right h0,ite_eq_left hm]
    rw [maskedValue_singleton,sub_self,he,neg_zero]
  ext i j
  have hr := rank.isLt
  have hi := i.isLt
  simp only [splitChildren,ite_eq_right h0,ite_eq_right hm,Matrix.sub_apply,
    Matrix.neg_apply,RangeAlignment.lowerLeftMask,entryMask]
  by_cases hir : i.val < rank.val
  · have hfirst : 0 ≤ i.val ∧ i.val < 0+rank.val := by omega
    simp [maskedValue,rowBlockStart,hfirst,hir]
  · have hfirst : ¬(0 ≤ i.val ∧ i.val < 0+rank.val) := by omega
    have hsecond : rank.val ≤ i.val ∧ i.val < rank.val+(node.order-rank.val) := by omega
    by_cases hjr : j.val < rank.val
    · simp [maskedValue,rowBlockStart,hfirst,hsecond,hir,hjr]
    · simp [maskedValue,rowBlockStart,hfirst,hsecond,hir,hjr]

theorem maskedValue_splitChildren_norm (node : BlockNode) (horizontal : Bool)
    (rank : Fin (node.order+1)) (A : Matrix (Fin node.order) (Fin node.order) ℂ) :
    spectralNorm (maskedValue (splitChildren node horizontal rank) A-A)=
      spectralNorm (RangeAlignment.lowerLeftMask (fun i => decide (i.val < rank.val)) A) := by
  rw [maskedValue_splitChildren]
  simp only [spectralNorm_eq_l2_opNorm,norm_neg]
end SchurFormal.SubdivisionValue
