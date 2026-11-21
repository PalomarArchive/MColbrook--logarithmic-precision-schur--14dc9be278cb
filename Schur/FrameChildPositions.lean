module
public import Schur.FrameRefinementExtraction
public import Schur.FlattenPrefix
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

theorem flatMap_child_positions (frames : List FrameData)
    (hp : Placed 0 frames) (hv : ValidFrameChildren frames)
    (pre post : List BlockNode) (node : BlockNode)
    (h : frames.flatMap FrameData.children=pre++node::post) :
    ∃ before : List FrameData,∃ frame : FrameData,∃ after : List FrameData,
    ∃ localPre localPost : List BlockNode,
      frames=before++frame::after ∧ frame.children=localPre++node::localPost ∧
      pre=before.flatMap FrameData.children++localPre ∧
      post=localPost++after.flatMap FrameData.children ∧
      (pre.map BlockNode.order).sum=frame.start+(localPre.map BlockNode.order).sum := by
  obtain ⟨before,frame,after,localPre,localPost,hframes,hchildren,hprefix,hpost⟩ :=
    flatMap_prefix_decomposition frames pre post node h
  have hp' : Placed 0 (before++frame::after) := by rw [← hframes]; exact hp
  have hv' : ValidFrameChildren (before++frame::after) := by rw [← hframes]; exact hv
  refine ⟨before,frame,after,localPre,localPost,hframes,hchildren,hprefix,hpost,?_⟩
  rw [hprefix]
  exact refined_prefix_start before after frame hp' hv' localPre

theorem masked_child_nested_extract {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n) (hp : Placed 0 frames)
    (hv : ValidFrameChildren frames) (A : Matrix (Fin n) (Fin n) ℂ)
    (i : Fin frames.length)
    (hparent : (frames.get i).start+(frames.get i).oldNode.order ≤ n)
    (localStart r : ℕ) (hinner : localStart+r ≤ (frames.get i).oldNode.order) :
    (maskedValue (frames.flatMap FrameData.children) A).submatrix
      (blockEmbedding n ((frames.get i).start+localStart) r (by omega))
      (blockEmbedding n ((frames.get i).start+localStart) r (by omega))=
      (maskedValue (frames.get i).children (A.submatrix
        (blockEmbedding n (frames.get i).start (frames.get i).oldNode.order hparent)
        (blockEmbedding n (frames.get i).start (frames.get i).oldNode.order hparent))).submatrix
        (blockEmbedding (frames.get i).oldNode.order localStart r hinner)
        (blockEmbedding (frames.get i).oldNode.order localStart r hinner) := by
  rw [← nested_submatrix (maskedValue (frames.flatMap FrameData.children) A)
    (frames.get i).start (frames.get i).oldNode.order localStart r hparent hinner]
  rw [maskedValue_parent_extract frames hsum hp hv A i hparent]

theorem refined_child_bounds {n : ℕ} (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n) (hp : Placed 0 frames)
    (hv : ValidFrameChildren frames)
    (before after : List FrameData) (frame : FrameData) (hframes : frames=before++frame::after)
    (localPre localPost : List BlockNode) (node : BlockNode)
    (hchildren : frame.children=localPre++node::localPost) :
    frame.start+frame.oldNode.order ≤ n ∧
      (localPre.map BlockNode.order).sum+node.order ≤ frame.oldNode.order ∧
      frame.start+(localPre.map BlockNode.order).sum+node.order ≤ n := by
  have hp' : Placed 0 (before++frame::after) := by rw [← hframes]; exact hp
  have hstart := Placed_append_start before after frame 0 hp'
  have hs' : ((before++frame::after).map (fun f => f.oldNode.order)).sum=n := by
    rw [← hframes]
    exact hsum
  simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at hs'
  have hparent : frame.start+frame.oldNode.order ≤ n := by omega
  have hmem : frame ∈ frames := by rw [hframes]; simp
  have hvalid := hv frame hmem
  have hlocalSum : ((localPre++node::localPost).map BlockNode.order).sum=frame.oldNode.order := by
    rw [← hchildren]
    exact hvalid
  have hinner := partition_extract_bound localPre localPost node frame.oldNode.order hlocalSum
  exact ⟨hparent,hinner,by omega⟩
end SchurFormal.SubdivisionValue
