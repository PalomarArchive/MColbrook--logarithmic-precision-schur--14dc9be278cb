module
public import Schur.BFSCellMutation
public import Schur.SubdivisionPartition
public section
namespace SchurFormal.BFSPhysical
open SchurFormal.Operational SubdivisionValue CellStorage
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

@[expose] def StoredCells (memory : ℕ→BinaryFloat) (base : ℕ) : ℕ→List BlockNode→Prop
  | _,[] => True
  | offset,node::rest => storedCell memory base offset=node.cell ∧
      StoredCells memory base (offset+node.order) rest

theorem storedCells_append (memory : ℕ→BinaryFloat) (base offset : ℕ) (pre post : List BlockNode) :
    StoredCells memory base offset (pre++post) ↔
      StoredCells memory base offset pre ∧
      StoredCells memory base (offset+(pre.map BlockNode.order).sum) post := by
  induction pre generalizing offset with
  | nil => simp [StoredCells]
  | cons node pre ih =>
    simp only [List.cons_append,StoredCells,ih,List.map_cons,List.sum_cons]
    simp only [Nat.add_assoc,and_assoc]

theorem storedCells_transfer (memory memory' : ℕ→BinaryFloat) (base offset : ℕ)
    (nodes : List BlockNode) (hpos : PositiveNodes nodes)
    (h : StoredCells memory base offset nodes)
    (hFrame : ∀leader,offset≤leader → leader<offset+(nodes.map BlockNode.order).sum →
      storedCell memory' base leader=storedCell memory base leader) :
    StoredCells memory' base offset nodes := by
  induction nodes generalizing offset with
  | nil => trivial
  | cons node rest ih =>
    have hn : 0<node.order := hpos node (by simp)
    have ht : PositiveNodes rest := fun next hm=>hpos next (by simp [hm])
    refine ⟨?_,?_⟩
    · rw [hFrame offset le_rfl (by simp only [List.map_cons,List.sum_cons]; omega)]
      exact h.1
    · apply ih (offset+node.order) ht h.2
      intro leader hlo hhi
      apply hFrame leader (by omega)
      simpa only [List.map_cons,List.sum_cons,Nat.add_assoc] using hhi

/-- The old cell at a parent leader is available before any of its children are changed. -/
theorem storedCells_parent (memory : ℕ→BinaryFloat) (base offset : ℕ)
    (pre post : List BlockNode) (node : BlockNode)
    (h : StoredCells memory base offset (pre++node::post)) :
    storedCell memory base (offset+(pre.map BlockNode.order).sum)=node.cell :=
  ((storedCells_append memory base offset pre (node::post)).mp h).2.1

/-- Replacing one parent by two positive children preserves the literal leader-cell representation. -/
theorem storedCells_split (memory memory' : ℕ→BinaryFloat) (base offset n : ℕ)
    (pre post : List BlockNode) (node lower upper : BlockNode) (rank : ℕ)
    (hpos : PositiveNodes (pre++node::post))
    (hsum : offset+((pre++node::post).map BlockNode.order).sum=n)
    (hCells : StoredCells memory base offset (pre++node::post))
    (hlo : lower.order=rank) (hhi : upper.order=node.order-rank)
    (hrank : 0<rank) (hfull : rank<node.order)
    (hLower : storedCell memory' base (offset+(pre.map BlockNode.order).sum)=lower.cell)
    (hUpper : storedCell memory' base (offset+(pre.map BlockNode.order).sum+rank)=upper.cell)
    (hFrame : ∀leader,leader<n →
      leader≠offset+(pre.map BlockNode.order).sum →
      leader≠offset+(pre.map BlockNode.order).sum+rank →
      storedCell memory' base leader=storedCell memory base leader) :
    StoredCells memory' base offset (pre++lower::upper::post) := by
  have hprePos : PositiveNodes pre := (positiveNodes_append pre (node::post)).mp hpos |>.1
  have hpostPos : PositiveNodes post := by
    intro next hm
    exact hpos next (by simp [hm])
  obtain ⟨hpre,hrest⟩ := (storedCells_append memory base offset pre (node::post)).mp hCells
  have htotal : offset+(pre.map BlockNode.order).sum+node.order+(post.map BlockNode.order).sum=n := by
    simpa only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,Nat.add_assoc] using hsum
  apply (storedCells_append memory' base offset pre (lower::upper::post)).mpr
  constructor
  · apply storedCells_transfer memory memory' base offset pre hprePos hpre
    intro leader hlo' hhi'
    exact hFrame leader (by omega) (by omega) (by omega)
  · change storedCell memory' base (offset+(pre.map BlockNode.order).sum)=lower.cell ∧
      storedCell memory' base (offset+(pre.map BlockNode.order).sum+lower.order)=upper.cell ∧
      StoredCells memory' base (offset+(pre.map BlockNode.order).sum+lower.order+upper.order) post
    refine ⟨hLower,by simpa only [hlo] using hUpper,?_⟩
    have hend : offset+(pre.map BlockNode.order).sum+lower.order+upper.order=
        offset+(pre.map BlockNode.order).sum+node.order := by omega
    rw [hend]
    apply storedCells_transfer memory memory' base _ post hpostPos hrest.2
    intro leader hlo' hhi'
    exact hFrame leader (by omega) (by omega) (by omega)

end SchurFormal.BFSPhysical
