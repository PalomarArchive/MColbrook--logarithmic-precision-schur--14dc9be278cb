module
public import Schur.BFSStoredCells
public section
namespace SchurFormal.BFSPhysical
open SchurFormal.Operational SubdivisionValue CellStorage
set_option backward.isDefEq.respectTransparency false

theorem storedCells_replace (memory memory' : ℕ→BinaryFloat) (base offset n : ℕ)
    (pre post : List BlockNode) (node child : BlockNode)
    (hpos : PositiveNodes (pre++node::post))
    (hsum : offset+((pre++node::post).map BlockNode.order).sum=n)
    (hCells : StoredCells memory base offset (pre++node::post)) (horder : child.order=node.order)
    (hChild : storedCell memory' base (offset+(pre.map BlockNode.order).sum)=child.cell)
    (hFrame : ∀leader,leader<n → leader≠offset+(pre.map BlockNode.order).sum →
      storedCell memory' base leader=storedCell memory base leader) :
    StoredCells memory' base offset (pre++child::post) := by
  have hprePos : PositiveNodes pre := (positiveNodes_append pre (node::post)).mp hpos |>.1
  have hpostPos : PositiveNodes post := by
    intro next hm
    exact hpos next (by simp [hm])
  have hnode : 0<node.order := hpos node (by simp)
  obtain ⟨hpre,hrest⟩ := (storedCells_append memory base offset pre (node::post)).mp hCells
  have htotal : offset+(pre.map BlockNode.order).sum+node.order+(post.map BlockNode.order).sum=n := by
    simpa only [List.map_append,List.sum_append,List.map_cons,List.sum_cons,Nat.add_assoc] using hsum
  apply (storedCells_append memory' base offset pre (child::post)).mpr
  constructor
  · apply storedCells_transfer memory memory' base offset pre hprePos hpre
    intro leader hlo hhi
    exact hFrame leader (by omega) (by omega)
  · refine ⟨hChild,?_⟩
    rw [horder]
    apply storedCells_transfer memory memory' base _ post hpostPos hrest.2
    intro leader hlo hhi
    exact hFrame leader (by omega) (by omega)

end SchurFormal.BFSPhysical
