module
public import Schur.BFSLoopAppend
public import Schur.CopyOutside
public section
namespace SchurFormal.BFSPhysical
open SchurFormal.Operational SubdivisionValue CopyVM MultiplyVM
set_option backward.isDefEq.respectTransparency false

theorem validFrameChildren_order (frames : List FrameData)
    (h : ∀ f ∈ frames, ValidFrameChildren f) :
    ((frames.flatMap FrameData.children).map BlockNode.order).sum=
      (frames.map (fun f => f.oldNode.order)).sum := by
  induction frames with
  | nil => simp
  | cons f rest ih =>
    have hf := (h f (by simp)).2
    have ht := ih (fun g hg => h g (by simp [hg]))
    simpa only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,
      List.sum_cons,hf] using congrArg (fun x => f.oldNode.order+x) ht

theorem SweepMemory.child_prefix_order {n : ℕ} (memory : ℕ → BinaryFloat)
    (ptr : SweepBuffers) (S Q : Matrix (Fin n) (Fin n) ℂ) (old : List BlockNode)
    (frames : List FrameData) (rest : List BlockNode) (offset : ℕ)
    (h : SweepMemory memory ptr S Q old frames rest offset) :
    (frames.flatMap FrameData.children |>.map BlockNode.order).sum=offset :=
  (validFrameChildren_order frames h.children).trans h.offset_sum.symm

theorem frameCopy_memory_outside (s : MachineState copyProgram)
    (n m source target start : ℕ) (hbound : start+m ≤ n)
    (a : ℕ) (ha : a<target ∨ target+2*n*n ≤ a) :
    (copyAfter s (FrameStorage.frameCopyConfig n m source target start)).memory a=s.memory a := by
  apply copyAfter_memory_outside_all
  intro i hi j hj e
  change i<m at hi
  change j<m at hj
  have hi' : start+i<n := by omega
  have hj' : start+j<n := by omega
  have hb := address_bounds (base:=target) hi' hj'
  have he := e.isLt
  simp only [targetAddress,FrameStorage.frameCopyConfig]
  change a≠address target n (start+i) (start+j)+e.val
  omega

end SchurFormal.BFSPhysical
