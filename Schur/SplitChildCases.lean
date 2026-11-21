module
public import Schur.LocalSplitValue
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

theorem singleton_prefix_position {α : Type*} (a node : α) (pre post : List α)
    (h : [a]=pre++node::post) : pre=[] ∧ node=a ∧ post=[] := by
  have hh := congrArg List.length h
  simp only [List.length_cons,List.length_nil,List.length_append] at hh
  have hp : pre=[] := List.eq_nil_of_length_eq_zero (by omega)
  have hq : post=[] := List.eq_nil_of_length_eq_zero (by omega)
  subst pre
  subst post
  exact ⟨rfl,(List.cons.inj h).1.symm,rfl⟩

theorem double_prefix_position {α : Type*} (a b node : α) (pre post : List α)
    (h : [a,b]=pre++node::post) :
    (pre=[] ∧ node=a ∧ post=[b]) ∨ (pre=[a] ∧ node=b ∧ post=[]) := by
  cases pre with
  | nil =>
    obtain ⟨hn,hp⟩ := List.cons.inj h
    exact Or.inl ⟨rfl,hn.symm,hp.symm⟩
  | cons first rest =>
    simp only [List.cons_append] at h
    obtain ⟨hf,ht⟩ := List.cons.inj h
    obtain ⟨hr,hn,hp⟩ := singleton_prefix_position b node rest post ht
    subst rest
    subst first
    exact Or.inr ⟨rfl,hn,hp⟩

theorem splitChildren_position_cases (node child : BlockNode) (horizontal : Bool)
    (rank : Fin (node.order+1)) (pre post : List BlockNode)
    (h : splitChildren node horizontal rank=pre++child::post) :
    (rank.val=0 ∧ pre=[] ∧ child=⟨node.order,node.cell.bisect horizontal false⟩ ∧ post=[]) ∨
    (rank.val≠0 ∧ rank.val=node.order ∧ pre=[] ∧
      child=⟨node.order,node.cell.bisect horizontal true⟩ ∧ post=[]) ∨
    (¬(rank.val=0 ∨ rank.val=node.order) ∧ pre=[] ∧
      child=⟨rank.val,node.cell.bisect horizontal true⟩ ∧
      post=[⟨node.order-rank.val,node.cell.bisect horizontal false⟩]) ∨
    (¬(rank.val=0 ∨ rank.val=node.order) ∧
      pre=[⟨rank.val,node.cell.bisect horizontal true⟩] ∧
      child=⟨node.order-rank.val,node.cell.bisect horizontal false⟩ ∧ post=[]) := by
  unfold splitChildren at h
  split_ifs at h with h0 hm
  · obtain ⟨hp,hc,hq⟩ := singleton_prefix_position _ child pre post h
    exact Or.inl ⟨h0,hp,hc,hq⟩
  · obtain ⟨hp,hc,hq⟩ := singleton_prefix_position _ child pre post h
    exact Or.inr (Or.inl ⟨h0,hm,hp,hc,hq⟩)
  · have hnt : ¬(rank.val=0 ∨ rank.val=node.order) := by tauto
    rcases double_prefix_position _ _ child pre post h with ⟨hp,hc,hq⟩|⟨hp,hc,hq⟩
    · exact Or.inr (Or.inr (Or.inl ⟨hnt,hp,hc,hq⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hnt,hp,hc,hq⟩))
end SchurFormal.SubdivisionValue
