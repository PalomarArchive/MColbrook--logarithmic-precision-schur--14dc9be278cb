module
public import Schur.PartitionMarkers
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

@[expose] def partitionMarker (nodes : List BlockNode) (n i : ℕ) : Bool :=
  decide (i=n) || boundaryMarker nodes i

theorem partitionMarker_end (nodes : List BlockNode) (n : ℕ) : partitionMarker nodes n n=true := by
  simp [partitionMarker]

theorem partitionMarker_before_end (nodes : List BlockNode) (n i : ℕ) (hi : i < n) :
    partitionMarker nodes n i=boundaryMarker nodes i := by
  simp [partitionMarker,show i≠n by omega]

theorem rowBlockStart_parent_inside (nodes pre post : List BlockNode) (node : BlockNode)
    (hparts : nodes=pre++node::post) (i : ℕ)
    (hlo : (pre.map BlockNode.order).sum ≤ i)
    (hhi : i < (pre.map BlockNode.order).sum+node.order) :
    rowBlockStart nodes 0 i=some (pre.map BlockNode.order).sum := by
  rw [hparts,rowBlockStart_append_after pre (node::post) 0 i (by omega)]
  simp only [Nat.zero_add]
  rw [rowBlockStart,ite_eq_left ⟨hlo,hhi⟩]

theorem partitionMarker_parent_interior (nodes pre post : List BlockNode) (node : BlockNode)
    (n : ℕ) (hparts : nodes=pre++node::post)
    (hsum : (nodes.map BlockNode.order).sum=n) (i : ℕ)
    (hlo : (pre.map BlockNode.order).sum < i)
    (hhi : i < (pre.map BlockNode.order).sum+node.order) :
    partitionMarker nodes n i=false := by
  have hcount : (pre.map BlockNode.order).sum+node.order+(post.map BlockNode.order).sum=n := by
    rw [hparts] at hsum
    simpa only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,Nat.add_assoc] using hsum
  have hi : i < n := by omega
  have hrow := rowBlockStart_parent_inside nodes pre post node hparts i hlo.le hhi
  rw [partitionMarker_before_end nodes n i hi]
  simp [boundaryMarker,hrow,show (pre.map BlockNode.order).sum≠i by omega]

theorem partitionMarker_parent_end (nodes pre post : List BlockNode) (node : BlockNode)
    (n : ℕ) (hparts : nodes=pre++node::post)
    (hpos : PositiveNodes nodes) (hsum : (nodes.map BlockNode.order).sum=n) :
    partitionMarker nodes n ((pre.map BlockNode.order).sum+node.order)=true := by
  let start := (pre.map BlockNode.order).sum
  have hcount : start+node.order+(post.map BlockNode.order).sum=n := by
    rw [hparts] at hsum
    simpa only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,Nat.add_assoc] using hsum
  by_cases hend : start+node.order=n
  · change partitionMarker nodes n (start+node.order)=true
    rw [hend]
    exact partitionMarker_end nodes n
  have hstop : start+node.order < n := by omega
  cases post with
  | nil => simp only [List.map_nil,List.sum_nil,Nat.add_zero] at hcount; omega
  | cons next rest =>
    have hnext : 0 < next.order := hpos next (by rw [hparts]; simp)
    have hrow : rowBlockStart nodes 0 (start+node.order)=some (start+node.order) := by
      rw [hparts,rowBlockStart_append_after pre (node::next::rest) 0 (start+node.order) (by omega)]
      simp only [Nat.zero_add]
      change rowBlockStart (node::next::rest) start (start+node.order)=some (start+node.order)
      rw [rowBlockStart,ite_eq_right (by omega),rowBlockStart,ite_eq_left (by omega)]
    change partitionMarker nodes n (start+node.order)=true
    rw [partitionMarker_before_end nodes n _ hstop]
    simp [boundaryMarker,hrow]

theorem partitionMarker_parent_next (nodes pre post : List BlockNode) (node : BlockNode)
    (n : ℕ) (hparts : nodes=pre++node::post)
    (hpos : PositiveNodes nodes) (hsum : (nodes.map BlockNode.order).sum=n) :
    0 < node.order ∧
      (∀ i,(pre.map BlockNode.order).sum < i →
        i < (pre.map BlockNode.order).sum+node.order → partitionMarker nodes n i=false) ∧
      partitionMarker nodes n ((pre.map BlockNode.order).sum+node.order)=true := by
  exact ⟨hpos node (by rw [hparts]; simp),
    fun i hlo hhi => partitionMarker_parent_interior nodes pre post node n hparts hsum i hlo hhi,
    partitionMarker_parent_end nodes pre post node n hparts hpos hsum⟩
end SchurFormal.SubdivisionValue
