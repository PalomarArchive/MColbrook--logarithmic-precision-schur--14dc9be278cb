module
public import Schur.BFSLoopInvariant
public section
namespace SchurFormal.BFSPhysical
open SchurFormal.Operational SubdivisionValue MultiplyVM
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- Static non-aliasing for the scalar identity store. -/
structure ScalarStoreSafe (ptr : SweepBuffers) (n point : ℕ) : Prop where
  schur : point<ptr.schur ∨ ptr.schur+2*n*n ≤ point
  basis : point<ptr.basis ∨ ptr.basis+2*n*n ≤ point
  cells : point<ptr.cells ∨ ptr.cells+4*n ≤ point
  markers : point<ptr.markers ∨ ptr.markers+n<point
  snapshot : point<ptr.snapshot ∨ ptr.snapshot+n<point

theorem memoryMatrix_point_frame {n : ℕ} (memory : ℕ → BinaryFloat)
    (base point : ℕ) (v : BinaryFloat) (hs : point<base ∨ base+2*n*n ≤ point) :
    memoryMatrix n base (Function.update memory point v)=memoryMatrix n base memory := by
  funext i j
  have ha := address_bounds (base:=base) i.isLt j.isLt
  have hr : address base n i.val j.val≠point := by omega
  have hi : address base n i.val j.val+1≠point := by omega
  apply Complex.ext
  · change realValue ((Function.update memory point v) (address base n i.val j.val))=_
    rw [Function.update_of_ne hr]
    rfl
  · change realValue ((Function.update memory point v) (address base n i.val j.val+1))=_
    rw [Function.update_of_ne hi]
    rfl

/-- The scalar visit preserves the entire physical sweep invariant and adds
the same identity frame as the value-level source fold. -/
theorem scalar_sweep_memory {n : ℕ} (memory : ℕ → BinaryFloat)
    (ptr : SweepBuffers) (S Q : Matrix (Fin n) (Fin n) ℂ) (old : List BlockNode)
    (frames : List FrameData) (node : BlockNode) (rest : List BlockNode) (offset : ℕ)
    (h : SweepMemory memory ptr S Q old frames (node::rest) offset)
    (horder : node.order=1) (one : BinaryFloat) (hone : realValue one=1)
    (hSafe : ScalarStoreSafe ptr n (address ptr.frame n offset offset)) :
    SweepMemory (Function.update memory (address ptr.frame n offset offset) one)
      ptr S Q old (frames++[⟨offset,node,1,[node]⟩]) rest (offset+1) := by
  let point := address ptr.frame n offset offset
  let next := Function.update memory point one
  let frame : FrameData := ⟨offset,node,1,[node]⟩
  obtain ⟨hNode,hEnd⟩ := SweepMemory.next_positive memory ptr S Q old frames node rest offset h
  have hBefore := SweepMemory.frames_before memory ptr S Q old frames (node::rest) offset h
  have hPhysical : PhysicalPartition next n ptr.markers ptr.cells
      (frames.flatMap FrameData.children++node::rest) := by
    apply physicalPartition_memory_frame memory next n ptr.markers ptr.cells _ h.partition
    intro a ha
    have hNe : a≠point := by
      rcases ha with ha | ha
      · have hs := hSafe.cells; change point<ptr.cells ∨ ptr.cells+4*n ≤ point at hs
        omega
      · have hs := hSafe.markers; change point<ptr.markers ∨ ptr.markers+n<point at hs
        omega
    exact Function.update_of_ne hNe _ _
  constructor
  · exact h.old_positive
  · exact h.old_sum
  · simpa only [List.map_append,List.map_cons,List.map_nil,List.append_assoc,
      List.singleton_append,frame] using h.old_decomposition
  · apply Placed_snoc h.placement frame
    simpa only [frame,Nat.zero_add] using h.offset_sum
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact h.children f hf
    · have he : f=frame := List.mem_singleton.mp hf
      subst f
      refine ⟨?_,?_⟩
      · intro x hx
        have he : x=node := List.mem_singleton.mp hx
        simpa only [he] using hNode
      · simp [frame]
  · simp only [List.map_append,List.sum_append,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero,frame]
    have he := h.offset_sum
    omega
  · simpa only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.append_assoc,List.singleton_append,frame] using hPhysical
  · intro i hi
    have hNe : ptr.snapshot+i≠point := by
      have hs := hSafe.snapshot
      change point<ptr.snapshot ∨ ptr.snapshot+n<point at hs
      omega
    change realValue (next (ptr.snapshot+i))=0 ↔ _
    rw [show next (ptr.snapshot+i)=memory (ptr.snapshot+i) from Function.update_of_ne hNe _ _]
    exact h.snapshot i hi
  · exact (memoryMatrix_point_frame memory ptr.schur point one hSafe.schur).trans h.schur
  · exact (memoryMatrix_point_frame memory ptr.basis point one hSafe.basis).trans h.basis
  · exact scalar_frame_appends memory ptr.frame frames frame one horder rfl hEnd hBefore h.frame hone

end SchurFormal.BFSPhysical
