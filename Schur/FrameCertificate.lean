module
public import Schur.PartitionCellAssembly
public import Schur.FrameSimilarityValue
public import Schur.SplitMaskValue
public section
namespace SchurFormal.SubdivisionValue
set_option backward.isDefEq.respectTransparency false

@[expose] def FrameCertificate {n : ℕ}
    (S : Matrix (Fin n) (Fin n) ℂ) (lam0 : Fin n→ℂ)
    (eta q d : ℝ) (frame : FrameData) : Prop :=
  ∃ C Z : Matrix (Fin frame.oldNode.order) (Fin frame.oldNode.order) ℂ,
    extractBlockValue S frame.start frame.oldNode.order=some C ∧
    Z ∈ Matrix.unitaryGroup (Fin frame.oldNode.order) ℂ ∧
    spectralNorm (frame.basis-Z) ≤ q ∧
    spectralNorm (maskedValue frame.children (Z.conjTranspose*C*Z)-Z.conjTranspose*C*Z) ≤ 9*d/16 ∧
    ∀ raw : Matrix (Fin frame.oldNode.order) (Fin frame.oldNode.order) ℂ,
      spectralNorm (raw-Z.conjTranspose*C*Z) ≤ 12*q →
      BlockSpectralCells (maskedValue frame.children raw) frame.children lam0 eta

theorem scalar_frameCertificate {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ)
    (lam0 : Fin n→ℂ) (eta q d : ℝ) (hq : 0 ≤ q) (hd : 0 ≤ d)
    (start : ℕ) (node : BlockNode) (hs : node.order=1) (hbound : start+node.order ≤ n) :
    FrameCertificate S lam0 eta q d ⟨start,node,1,[node]⟩ := by
  let C := S.submatrix (blockEmbedding n start node.order hbound) (blockEmbedding n start node.order hbound)
  refine ⟨C,1,extractBlockValue_eq S start node.order hbound,
    (Matrix.unitaryGroup (Fin node.order) ℂ).one_mem,?_,?_,?_⟩
  · simpa only [sub_self,spectralNorm_zero] using hq
  · rw [maskedValue_singleton,sub_self,spectralNorm_zero]
    positivity
  · intro raw hraw pre child post hparts hlarge A hA
    obtain ⟨hp,hchild,hpost⟩ := singleton_prefix_position node child pre post hparts
    have hc : child.order=1 := (congrArg BlockNode.order hchild).trans hs
    omega

theorem frameCertificate_comparisons {n : ℕ} (S : Matrix (Fin n) (Fin n) ℂ)
    (lam0 : Fin n→ℂ) (eta q d : ℝ) (frames : List FrameData)
    (hsum : (frames.map (fun f => f.oldNode.order)).sum=n) (hp : Placed 0 frames)
    (hcert : ∀ frame∈frames,FrameCertificate S lam0 eta q d frame) :
    ∃ Z : ∀ i : Fin frames.length,Matrix (Fin (frameSize frames i)) (Fin (frameSize frames i)) ℂ,
      (∀ i,Z i ∈ Matrix.unitaryGroup (Fin (frameSize frames i)) ℂ) ∧
      (∀ i,spectralNorm ((frames.get i).basis-Z i) ≤ q) ∧
      (∀ i,spectralNorm (maskedValue (frames.get i).children
        ((Z i).conjTranspose*frameDiagonalBlock frames hsum S i*Z i)-
        (Z i).conjTranspose*frameDiagonalBlock frames hsum S i*Z i) ≤ 9*d/16) ∧
      (∀ i raw,spectralNorm (raw-(Z i).conjTranspose*frameDiagonalBlock frames hsum S i*Z i) ≤ 12*q →
        BlockSpectralCells (maskedValue (frames.get i).children raw) (frames.get i).children lam0 eta) := by
  classical
  have hh : ∀ i : Fin frames.length,FrameCertificate S lam0 eta q d (frames.get i) :=
    fun i => hcert (frames.get i) (List.get_mem frames i)
  choose C Z hC hZ hClose hDiscard hCells using hh
  have hblock (i : Fin frames.length) : C i=frameDiagonalBlock frames hsum S i := by
    have hbound : (frames.get i).start+(frames.get i).oldNode.order ≤ n := by
      by_contra h
      have hf := hC i
      rw [extractBlockValue,dite_eq_right h] at hf
      cases hf
    rw [frameDiagonalBlock_eq_extract frames hsum hp S i hbound]
    have hc := hC i
    rw [extractBlockValue_eq S _ _ hbound] at hc
    exact (Option.some.inj hc).symm
  refine ⟨Z,hZ,hClose,?_,?_⟩
  · intro i
    rw [← hblock i]
    exact hDiscard i
  · intro i raw hraw
    rw [← hblock i] at hraw
    exact hCells i raw hraw
end SchurFormal.SubdivisionValue
