module
public import Schur.FrameBlockStructure
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

@[expose] noncomputable def partitionFrames : List BlockNode→ℕ→List FrameData
  | [],_ => []
  | node::rest,offset => ⟨offset,node,1,[node]⟩::partitionFrames rest (offset+node.order)

theorem partitionFrames_placed (nodes : List BlockNode) (offset : ℕ) :
    Placed offset (partitionFrames nodes offset) := by
  induction nodes generalizing offset with
  | nil => exact Placed.nil offset
  | cons node rest ih => exact Placed.cons rfl (ih (offset+node.order))

theorem partitionFrames_oldNodes (nodes : List BlockNode) (offset : ℕ) :
    (partitionFrames nodes offset).map FrameData.oldNode=nodes := by
  induction nodes generalizing offset with
  | nil => rfl
  | cons node rest ih =>
    simp only [partitionFrames,List.map_cons]
    rw [ih]

theorem partitionFrames_order_sum (nodes : List BlockNode) (offset : ℕ) :
    ((partitionFrames nodes offset).map (fun f => f.oldNode.order)).sum=
      (nodes.map BlockNode.order).sum := by
  have hh := congrArg (fun L : List BlockNode => (L.map BlockNode.order).sum)
    (partitionFrames_oldNodes nodes offset)
  rw [List.map_map] at hh
  have hf : BlockNode.order ∘ FrameData.oldNode=(fun f : FrameData => f.oldNode.order) := rfl
  rw [hf] at hh
  exact hh

theorem partitionFrames_validChildren (nodes : List BlockNode) (offset : ℕ) :
    ValidFrameChildren (partitionFrames nodes offset) := by
  induction nodes generalizing offset with
  | nil => simp [partitionFrames,ValidFrameChildren]
  | cons node rest ih =>
    intro frame hf
    rcases List.mem_cons.mp hf with hhead|htail
    · subst frame
      simp
    · exact ih (offset+node.order) frame htail

theorem partitionFrames_blockTriangular {n : ℕ} (nodes : List BlockNode)
    (hs : (nodes.map BlockNode.order).sum=n)
    (S : Matrix (Fin n) (Fin n) ℂ) (hS : maskedValue nodes S=S) :
    S.BlockTriangular (frameBlockIndex (partitionFrames nodes 0)
      ((partitionFrames_order_sum nodes 0).trans hs)) := by
  apply maskedValue_blockTriangular _ _ (partitionFrames_placed nodes 0) S
  rw [partitionFrames_oldNodes]
  exact hS

theorem partitionFrames_start_bound {n : ℕ} (nodes : List BlockNode)
    (hs : (nodes.map BlockNode.order).sum=n)
    (i : Fin (partitionFrames nodes 0).length)
    (hm : 0 < frameSize (partitionFrames nodes 0) i) :
    ((partitionFrames nodes 0).get i).start+frameSize (partitionFrames nodes 0) i ≤ n := by
  let frames := partitionFrames nodes 0
  have hsum := (partitionFrames_order_sum nodes 0).trans hs
  let last : Fin (frameSize frames i) := ⟨frameSize frames i-1,Nat.sub_lt hm (by decide)⟩
  have hh := (frameIndexEquiv frames hsum ⟨i,last⟩).isLt
  have hv := frameIndexEquiv_val frames hsum (partitionFrames_placed nodes 0) ⟨i,last⟩
  change (frameIndexEquiv frames hsum ⟨i,last⟩).val=(frames.get i).start+last.val at hv
  have hl : last.val=frameSize frames i-1 := rfl
  change (frames.get i).start+frameSize frames i ≤ n
  omega
end SchurFormal.SubdivisionValue
