module
public import Schur.SubdivisionPartition
public import Schur.LocalSplitCounters
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

@[expose] def EntryBudget (n : ℕ) (nodes : List BlockNode) (used : ℕ) : Prop :=
  used ≤ n^2*nodes.length

theorem positive_nodes_length_le (nodes : List BlockNode) (n : ℕ)
    (hp : PositiveNodes nodes) (hs : (nodes.map BlockNode.order).sum=n) :
    nodes.length ≤ n := by
  have hh := PartitionRefinement.length_le_sum _ ((positiveNodes_iff_map nodes).mp hp)
  simpa only [List.length_map,hs] using hh

theorem entryBudget_cap (n : ℕ) (nodes : List BlockNode) (used : ℕ)
    (hp : PositiveNodes nodes) (hs : (nodes.map BlockNode.order).sum=n)
    (hu : EntryBudget n nodes used) : used ≤ n^3 := by
  calc
    used ≤ n^2*nodes.length := hu
    _ ≤ n^2*n := Nat.mul_le_mul_left _ (positive_nodes_length_le nodes n hp hs)
    _ = n^3 := by ring

theorem refined_partition (pre post : List BlockNode) (node : BlockNode) (horizontal : Bool)
    (rank : Fin (node.order+1)) (n : ℕ)
    (hp : PositiveNodes (pre++node::post))
    (hs : ((pre++node::post).map BlockNode.order).sum=n) :
    PositiveNodes (pre++splitChildren node horizontal rank++post) ∧
      ((pre++splitChildren node horizontal rank++post).map BlockNode.order).sum=n := by
  have hnode : 0 < node.order := hp node (by simp)
  have hchildren : PositiveNodes (splitChildren node horizontal rank) :=
    (positiveNodes_iff_map _).mpr (splitChildren_positive node horizontal rank hnode)
  refine ⟨?_,?_⟩
  · intro child hc
    simp only [List.mem_append] at hc
    rcases hc with (hpre|hchild)|hpost
    · exact hp child (by simp [hpre])
    · exact hchildren child hchild
    · exact hp child (by simp [hpost])
  · simpa only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,splitChildren_sum,
      Nat.add_assoc] using hs

theorem refined_entryBudget (pre post : List BlockNode) (node : BlockNode) (horizontal : Bool)
    (rank : Fin (node.order+1)) (n used : ℕ)
    (hs : ((pre++node::post).map BlockNode.order).sum=n)
    (hu : EntryBudget n (pre++node::post) used) :
    EntryBudget n (pre++splitChildren node horizontal rank++post)
      (used+localDraws node.order rank) := by
  have hmn : node.order ≤ n := by
    exact (PartitionRefinement.member_le_sum _ node.order
      (List.mem_map.mpr ⟨node,by simp,rfl⟩)).trans_eq hs
  have hcharge : localDraws node.order rank ≤ n^2 :=
    (localDraws_le_square node.order rank).trans (Nat.pow_le_pow_left hmn 2)
  unfold EntryBudget at hu ⊢
  rw [List.length_append,List.length_append,splitChildren_length]
  by_cases ht : rank.val=0 ∨ rank.val=node.order
  · rw [ite_eq_left ht,localDraws,ite_eq_left ht,Nat.add_zero]
    simpa only [List.length_append,List.length_cons,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hu
  · rw [ite_eq_right ht]
    have hold : (pre++node::post).length=pre.length+1+post.length := by simp; omega
    rw [hold] at hu
    nlinarith

theorem packet_entry_reservation (pre post : List BlockNode) (node : BlockNode)
    (horizontal : Bool) (rank : Fin (node.order+1)) (n used : ℕ)
    (hp : PositiveNodes (pre++node::post))
    (hs : ((pre++node::post).map BlockNode.order).sum=n)
    (hu : EntryBudget n (pre++node::post) used)
    (ht : ¬(rank.val=0 ∨ rank.val=node.order)) :
    used+node.order*rank.val ≤ n^3 := by
  obtain ⟨hpos,hsum⟩ := refined_partition pre post node horizontal rank n hp hs
  have hbudget := refined_entryBudget pre post node horizontal rank n used hs hu
  have hh := entryBudget_cap n _ _ hpos hsum hbudget
  simpa only [localDraws,ite_eq_right ht] using hh

theorem processBlocks_some_entryBudget {cap n : ℕ} (tape : FairBitTape cap)
    (p : Controls) (horizontal : Bool) (S : Matrix (Fin n) (Fin n) ℂ)
    (nodes pre : List BlockNode) (offset start used : ℕ) (result : List FrameData×ℕ×ℕ)
    (hcap : p.entryCap=n^3)
    (hp : PositiveNodes (pre++nodes)) (hs : ((pre++nodes).map BlockNode.order).sum=n)
    (hu : EntryBudget n (pre++nodes) used)
    (h : processBlocks tape p horizontal S nodes offset start used=some result) :
    EntryBudget n (pre++result.1.flatMap FrameData.children) result.2.2 := by
  induction nodes generalizing pre offset start used result with
  | nil =>
    rw [processBlocks] at h
    split_ifs at h
    · have he := Option.some.inj h
      subst result
      simpa using hu
  | cons node rest ih =>
    rw [processBlocks] at h
    split_ifs at h with hn0 hn1
    · simp only [optionDo_some_iff,Option.some.injEq] at h
      obtain ⟨tail,hTail,hout⟩ := h
      subst result
      have heq : (pre++[node])++rest=pre++node::rest := by simp
      have ht := ih (pre:=pre++[node]) (offset:=offset+node.order) (start:=start)
        (used:=used) (result:=tail)
        (by rw [heq]; exact hp) (by rw [heq]; exact hs) (by rw [heq]; exact hu) hTail
      simpa only [List.flatMap_cons,List.append_assoc] using ht
    · simp only [optionDo_some_iff,Option.some.injEq] at h
      obtain ⟨C,hC,localResult,hLocal,tail,hTail,hout⟩ := h
      subst result
      have hused : used ≤ p.entryCap := by rw [hcap]; exact entryBudget_cap n _ used hp hs hu
      obtain ⟨hnext,hbits,hnextCap⟩ := localSplitValue_some_counters tape p.b p.newtonCount
        p.seriesCount p.ell p.wordWidth p.entryCap p.magnitude horizontal
        (node.cell.midpoint horizontal) C start used localResult hused hLocal
      obtain ⟨hp',hs'⟩ := refined_partition pre rest node horizontal localResult.rank n hp hs
      have hu' := refined_entryBudget pre rest node horizontal localResult.rank n used hs hu
      rw [← hnext] at hu'
      have heq : (pre++splitChildren node horizontal localResult.rank)++rest=
          pre++splitChildren node horizontal localResult.rank++rest := rfl
      have ht := ih (pre:=pre++splitChildren node horizontal localResult.rank)
        (offset:=offset+node.order) (start:=localResult.nextBit)
        (used:=localResult.nextEntry) (result:=tail) hp' hs' hu' hTail
      simpa only [List.flatMap_cons,List.append_assoc] using ht

theorem levelValue_some_entryBudget {cap n : ℕ} (tape : FairBitTape cap)
    (p : Controls) (horizontal : Bool) (s t : State n) (hcap : p.entryCap=n^3)
    (hp : PositiveNodes s.nodes) (hs : (s.nodes.map BlockNode.order).sum=n)
    (hu : EntryBudget n s.nodes s.usedEntries)
    (h : levelValue tape p horizontal s=some t) : EntryBudget n t.nodes t.usedEntries := by
  simp only [levelValue,optionDo_some_iff,Option.some.injEq] at h
  obtain ⟨work,hw,Y,hY,Q,hQ,left,hleft,raw,hraw,hout⟩ := h
  subst t
  exact processBlocks_some_entryBudget tape p horizontal s.S s.nodes [] 0 s.usedBits s.usedEntries
    work hcap hp hs hu hw

theorem iterateLevels_some_entryBudget {cap n : ℕ} (tape : FairBitTape cap)
    (p : Controls) (fuel level : ℕ) (s t : State n) (hcap : p.entryCap=n^3)
    (hp : PositiveNodes s.nodes) (hs : (s.nodes.map BlockNode.order).sum=n)
    (hu : EntryBudget n s.nodes s.usedEntries)
    (h : iterateLevels tape p fuel level s=some t) : EntryBudget n t.nodes t.usedEntries := by
  induction fuel generalizing level s t with
  | zero =>
    rw [iterateLevels] at h
    split_ifs at h
    · have he := Option.some.inj h
      subst t
      exact hu
  | succ fuel ih =>
    rw [iterateLevels] at h
    split_ifs at h
    · have he := Option.some.inj h
      subst t
      exact hu
    · simp only [optionDo_some_iff] at h
      obtain ⟨next,hn,ht⟩ := h
      obtain ⟨hp',hs'⟩ := levelValue_some_partition tape p _ s next hp hn
      have hu' := levelValue_some_entryBudget tape p _ s next hcap hp hs hu hn
      exact ih (level+1) next t hp' hs' hu' ht


theorem initialState_entryBudget {n : ℕ} (M0 : Matrix (Fin n) (Fin n) ℂ)
    (alphaX alphaY : ℝ) (start used : ℕ) (hu : used ≤ n^2) :
    EntryBudget n (initialState M0 alphaX alphaY start used).nodes
      (initialState M0 alphaX alphaY start used).usedEntries := by
  simpa only [initialState,EntryBudget,List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one] using hu

end SchurFormal.SubdivisionValue
