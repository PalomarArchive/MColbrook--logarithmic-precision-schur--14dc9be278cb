module
public import Schur.FrameChildPositions
public import Schur.PartitionCellAssembly
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

theorem frame_children_spectralCells {n : ℕ} (raw : Matrix (Fin n) (Fin n) ℂ)
    (frames : List FrameData) (hsum : (frames.map (fun f => f.oldNode.order)).sum=n)
    (hp : Placed 0 frames) (hv : ValidFrameChildren frames)
    (lam0 : Fin n→ℂ) (eta : ℝ)
    (hlocal : ∀ i : Fin frames.length,
      BlockSpectralCells (maskedValue (frames.get i).children (frameDiagonalBlock frames hsum raw i))
        (frames.get i).children lam0 eta) :
    PartitionSpectralCells (maskedValue (frames.flatMap FrameData.children) raw)
      (frames.flatMap FrameData.children) lam0 eta := by
  intro pre child post hparts hlarge D hD
  obtain ⟨before,frame,after,localPre,localPost,hframes,hchildren,hpre,hpost,hoff⟩ :=
    flatMap_child_positions frames hp hv pre post child hparts
  have hmem : frame ∈ frames := by rw [hframes]; simp
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmem
  subst frame
  obtain ⟨hparent,hinner,hglobal⟩ := refined_child_bounds frames hsum hp hv before after (frames.get i)
    hframes localPre localPost child hchildren
  have hD' : D=
      (maskedValue (frames.flatMap FrameData.children) raw).submatrix
        (blockEmbedding n ((frames.get i).start+(localPre.map BlockNode.order).sum) child.order hglobal)
        (blockEmbedding n ((frames.get i).start+(localPre.map BlockNode.order).sum) child.order hglobal) := by
    rw [hoff,extractBlockValue_eq _ _ _ hglobal] at hD
    exact (Option.some.inj hD).symm
  have heq := masked_child_nested_extract frames hsum hp hv raw i hparent
    (localPre.map BlockNode.order).sum child.order hinner
  have hLocalExtract : extractBlockValue
      (maskedValue (frames.get i).children (frameDiagonalBlock frames hsum raw i))
      (localPre.map BlockNode.order).sum child.order=some D := by
    rw [extractBlockValue_eq _ _ _ hinner]
    congr 1
    rw [frameDiagonalBlock_eq_extract frames hsum hp raw i hparent]
    exact heq.symm.trans hD'.symm
  exact hlocal i localPre child localPost hchildren hlarge D hLocalExtract
end SchurFormal.SubdivisionValue
