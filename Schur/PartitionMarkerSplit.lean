module
public import Schur.PartitionSentinel
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

theorem rowBlockStart_split (pre post : List BlockNode) (node lower upper : BlockNode)
    (r i : ℕ) (hlo : lower.order=r) (hhi : upper.order=node.order-r)
    (hr : r ≤ node.order) :
    let start := (pre.map BlockNode.order).sum
    rowBlockStart (pre++lower::upper::post) 0 i =
      if start+r ≤ i ∧ i < start+node.order then some (start+r)
      else rowBlockStart (pre++node::post) 0 i := by
  dsimp only
  let start := (pre.map BlockNode.order).sum
  by_cases hpre : i < start
  · rw [rowBlockStart_append_inside pre (lower::upper::post) 0 i (by omega) (by simpa using hpre),
      rowBlockStart_append_inside pre (node::post) 0 i (by omega) (by simpa using hpre),
      ite_eq_right (by omega)]
  have hs : start ≤ i := by omega
  rw [rowBlockStart_append_after pre (lower::upper::post) 0 i (by simpa using hs),
    rowBlockStart_append_after pre (node::post) 0 i (by simpa using hs)]
  simp only [Nat.zero_add]
  change rowBlockStart (lower::upper::post) start i =
    if start+r ≤ i ∧ i < start+node.order then some (start+r)
    else rowBlockStart (node::post) start i
  have hsum : start+r+(node.order-r)=start+node.order := by omega
  simp only [rowBlockStart,hlo,hhi,hsum]
  by_cases hend : i < start+node.order
  · by_cases hfirst : i < start+r
    · simp only [ite_eq_left (show start ≤ i ∧ i < start+r from ⟨hs,hfirst⟩),ite_eq_left (show start ≤ i ∧ i < start+node.order from ⟨hs,hend⟩),ite_eq_right (by omega : ¬(start+r ≤ i ∧ i < start+node.order))]
    · simp only [ite_eq_right (by omega : ¬(start ≤ i ∧ i < start+r)),
        ite_eq_left (by omega : start+r ≤ i ∧ i < start+node.order),ite_eq_left (show start ≤ i ∧ i < start+node.order from ⟨hs,hend⟩)]
  · simp only [ite_eq_right (by omega : ¬(start ≤ i ∧ i < start+r)),
      ite_eq_right (by omega : ¬(start+r ≤ i ∧ i < start+node.order)),ite_eq_right (by omega : ¬(start ≤ i ∧ i < start+node.order))]

theorem boundaryMarker_split (pre post : List BlockNode) (node lower upper : BlockNode)
    (r i : ℕ) (hlo : lower.order=r) (hhi : upper.order=node.order-r)
    (hr : 0 < r) (hrm : r < node.order) :
    boundaryMarker (pre++lower::upper::post) i =
      (boundaryMarker (pre++node::post) i || decide (i=(pre.map BlockNode.order).sum+r)) := by
  let start := (pre.map BlockNode.order).sum
  have hrow := rowBlockStart_split pre post node lower upper r i hlo hhi hrm.le
  dsimp only at hrow
  by_cases hu : start+r ≤ i ∧ i < start+node.order
  · have hold : rowBlockStart (pre++node::post) 0 i=some start :=
      rowBlockStart_parent_inside _ pre post node rfl i (by omega) hu.2
    have hnew : rowBlockStart (pre++lower::upper::post) 0 i=some (start+r) := by
      rw [hrow,ite_eq_left hu]
    have hstart : start≠i := by omega
    simp only [boundaryMarker,hold,hnew,Option.some.injEq]
    have he : start+r=i ↔ i=start+r := eq_comm
    have hstart' : ¬start=i := hstart
    simp only [hstart',decide_false,Bool.false_or]
    simp only [he]
    dsimp only [start]
  · have hnew : rowBlockStart (pre++lower::upper::post) 0 i=
        rowBlockStart (pre++node::post) 0 i := by rw [hrow,ite_eq_right hu]
    have hneq : i≠start+r := by intro he; subst i; apply hu; constructor <;> omega
    simp only [boundaryMarker,hnew]
    have hn : decide (i=(pre.map BlockNode.order).sum+r)=false := by exact decide_eq_false hneq
    rw [hn,Bool.or_false]

theorem partitionMarker_split (pre post : List BlockNode) (node lower upper : BlockNode)
    (n r i : ℕ) (hlo : lower.order=r) (hhi : upper.order=node.order-r)
    (hr : 0 < r) (hrm : r < node.order) :
    partitionMarker (pre++lower::upper::post) n i =
      (partitionMarker (pre++node::post) n i || decide (i=(pre.map BlockNode.order).sum+r)) := by
  rw [partitionMarker,boundaryMarker_split pre post node lower upper r i hlo hhi hr hrm,partitionMarker]
  exact (Bool.or_assoc _ _ _).symm

theorem marker_store_split (memory : ℕ→BinaryFloat) (marker n : ℕ)
    (pre post : List BlockNode) (node lower upper : BlockNode) (r : ℕ)
    (hlo : lower.order=r) (hhi : upper.order=node.order-r) (hr : 0 < r) (hrm : r < node.order)
    (one : BinaryFloat) (hone : realValue one≠0)
    (hmarkers : ∀i,i ≤ n →
      (realValue (memory (marker+i))=0 ↔ partitionMarker (pre++node::post) n i=false)) :
    ∀i,i ≤ n →
      (realValue ((Function.update memory (marker+(pre.map BlockNode.order).sum+r) one)
        (marker+i))=0 ↔ partitionMarker (pre++lower::upper::post) n i=false) := by
  intro i hi
  rw [partitionMarker_split pre post node lower upper n r i hlo hhi hr hrm]
  by_cases he : i=(pre.map BlockNode.order).sum+r
  · have ha : marker+i=marker+(pre.map BlockNode.order).sum+r := by omega
    simp [Function.update_apply,ha,he,hone,Nat.add_assoc]
  · have ha : marker+i≠marker+(pre.map BlockNode.order).sum+r := by omega
    simp only [Function.update_of_ne ha]
    simpa [he] using hmarkers i hi
end SchurFormal.SubdivisionValue
